open util/boolean

// ==================== SIGNATURES ====================

abstract sig Tier {}
one sig Free, Paid extends Tier {}

abstract sig SessionStatus {}
one sig Scheduled, Live, Historical extends SessionStatus {}

sig ApiKey {}

sig Session {
    var status: one SessionStatus,
    var cached: one Bool
}

sig Account {
    var tier: one Tier,
    var autoRenew: one Bool,
    var hasPaymentMethod: one Bool,
    var currentKey: one ApiKey,
    var revokedKeys: set ApiKey,
    var activeStreams: set Session
}

// ==================== FRAME & INITIAL PREDICATES ====================

pred billingUnchanged {
    tier' = tier
    autoRenew' = autoRenew
    hasPaymentMethod' = hasPaymentMethod
}

pred keysUnchanged {
    currentKey' = currentKey
    revokedKeys' = revokedKeys
}

pred sessionsUnchanged {
    status' = status
    cached' = cached
}

pred init {
    // Active API keys are unique; no key or stream starts revoked/active
    all disj a1, a2: Account | a1.currentKey != a2.currentKey
    all a: Account | no a.revokedKeys and no a.activeStreams
    // Free accounts never have auto-renewal enabled
    all a: Account | a.tier = Free implies a.autoRenew.isFalse
    // Only historical sessions may already be cached at startup
    all s: Session | s.status != Historical implies s.cached.isFalse
}

// ==================== ACCOUNT & BILLING ACTIONS ====================

// UC2: Upgrade Free -> Paid reusing a stored payment method
pred upgradeWithStoredMethod [a: Account] {
    a.tier = Free
    a.hasPaymentMethod.isTrue
    tier' = tier ++ (a -> Paid)
    autoRenew' = autoRenew ++ (a -> True)
    hasPaymentMethod' = hasPaymentMethod
    keysUnchanged and sessionsUnchanged
    activeStreams' = activeStreams
}

// UC2: Upgrade Free -> Paid submitting and storing a new method
pred upgradeWithNewMethod [a: Account] {
    a.tier = Free
    tier' = tier ++ (a -> Paid)
    autoRenew' = autoRenew ++ (a -> True)
    hasPaymentMethod' = hasPaymentMethod ++ (a -> True)
    keysUnchanged and sessionsUnchanged
    activeStreams' = activeStreams
}

// UC9: Successfully add or replace a stored payment method
pred addOrReplacePaymentMethod [a: Account] {
    hasPaymentMethod' = hasPaymentMethod ++ (a -> True)
    tier' = tier
    autoRenew' = autoRenew
    keysUnchanged and sessionsUnchanged
    activeStreams' = activeStreams
}

// UC9: Remove stored payment method (tier and autoRenew unchanged)
pred removePaymentMethod [a: Account] {
    a.hasPaymentMethod.isTrue
    hasPaymentMethod' = hasPaymentMethod ++ (a -> False)
    tier' = tier
    autoRenew' = autoRenew
    keysUnchanged and sessionsUnchanged
    activeStreams' = activeStreams
}

// UC7: Cancel auto-renewal (paid access kept until expiration)
pred cancelAutoRenew [a: Account] {
    a.tier = Paid
    a.autoRenew.isTrue
    autoRenew' = autoRenew ++ (a -> False)
    tier' = tier
    hasPaymentMethod' = hasPaymentMethod
    keysUnchanged and sessionsUnchanged
    activeStreams' = activeStreams
}

// UC6: Expiration with auto-renewal ON and successful charge
pred expireRenewSuccess [a: Account] {
    a.tier = Paid
    a.autoRenew.isTrue
    a.hasPaymentMethod.isTrue
    billingUnchanged and keysUnchanged and sessionsUnchanged
    activeStreams' = activeStreams
}

// UC6: Expiration downgrade (auto-renew OFF, no card, or charge failed)
pred expireDowngrade [a: Account] {
    a.tier = Paid
    tier' = tier ++ (a -> Free)
    autoRenew' = autoRenew ++ (a -> False)
    // Atomically terminate all active live streams for this account
    activeStreams' = activeStreams - (a <: activeStreams)
    // Any stored payment method stays on file
    hasPaymentMethod' = hasPaymentMethod
    keysUnchanged and sessionsUnchanged
}

// UC8: Regenerate API key, revoking the previous key immediately
pred regenerateApiKey [a: Account, newKey: ApiKey] {
    newKey not in (Account.currentKey + Account.revokedKeys)
    currentKey' = currentKey ++ (a -> newKey)
    revokedKeys' = revokedKeys + (a -> a.currentKey)
    billingUnchanged and sessionsUnchanged
    activeStreams' = activeStreams
}

// ==================== SESSION & DATA ACCESS ACTIONS ====================

// Session transitions from Scheduled to Live
pred startSession [s: Session] {
    s.status = Scheduled
    status' = status ++ (s -> Live)
    cached' = cached
    billingUnchanged and keysUnchanged
    activeStreams' = activeStreams
}

// Session ends (Live -> Historical) and closes all streams on it
pred endSession [s: Session] {
    s.status = Live
    status' = status ++ (s -> Historical)
    activeStreams' = activeStreams - (activeStreams :> s)
    cached' = cached
    billingUnchanged and keysUnchanged
}

// UC5: Paid consumer opens a live stream using valid API credentials
pred startLiveStream [a: Account, k: ApiKey, s: Session] {
    k = a.currentKey
    a.tier = Paid
    s.status = Live
    s not in a.activeStreams
    activeStreams' = activeStreams + (a -> s)
    billingUnchanged and keysUnchanged and sessionsUnchanged
}

// UC5: Consumer manually stops an active live stream
pred stopLiveStream [a: Account, s: Session] {
    s in a.activeStreams
    activeStreams' = activeStreams - (a -> s)
    billingUnchanged and keysUnchanged and sessionsUnchanged
}

// UC4: Consumer queries a historical session (fetches & caches if absent)
pred requestHistorical [a: Account, k: ApiKey, s: Session] {
    k = a.currentKey
    s.status = Historical
    cached' = cached ++ (s -> True)
    status' = status
    billingUnchanged and keysUnchanged
    activeStreams' = activeStreams
}

// Idle step allowing infinite lasso traces to pause cleanly
pred stutter {
    billingUnchanged and keysUnchanged and sessionsUnchanged
    activeStreams' = activeStreams
}

// ==================== TRACE EVOLUTION ====================

fact traces {
    init
    always (
        (some a: Account |
            upgradeWithStoredMethod[a] or
            upgradeWithNewMethod[a] or
            addOrReplacePaymentMethod[a] or
            removePaymentMethod[a] or
            cancelAutoRenew[a] or
            expireRenewSuccess[a] or
            expireDowngrade[a]
        ) or
        (some a: Account, newKey: ApiKey | regenerateApiKey[a, newKey]) or
        (some s: Session | startSession[s] or endSession[s]) or
        (some a: Account, k: ApiKey, s: Session |
            startLiveStream[a, k, s] or requestHistorical[a, k, s]
        ) or
        (some a: Account, s: Session | stopLiveStream[a, s]) or
        stutter
    )
}

// ==================== SAFETY & TEMPORAL ASSERTIONS ====================

assert noFreeAccountHasLiveStream {
    always (all a: Account | a.tier = Free implies no a.activeStreams)
}

assert onlyLiveSessionsAreStreamed {
    always (all a: Account, s: a.activeStreams | s.status = Live)
}

assert noScheduledSessionCachedOrStreamed {
    always (all s: Session |
        s.status = Scheduled implies
            (s.cached.isFalse and no (activeStreams.s))
    )
}

assert apiKeysAreGloballyUnique {
    always (all disj a1, a2: Account | a1.currentKey != a2.currentKey)
}

assert revokedKeysNeverReused {
    always (all k: Account.revokedKeys | k not in Account.currentKey)
}

assert revokedKeysCannotAccessData {
    always (all a: Account, k: a.revokedKeys, s: Session |
        not startLiveStream[a, k, s] and not requestHistorical[a, k, s]
    )
}

assert revocationIsMonotonic {
    always (all a: Account, k: a.revokedKeys | after (k in a.revokedKeys))
}

assert sessionLifecycleIsMonotonic {
    always (all s: Session |
        (s.status = Scheduled implies
            after (s.status in Scheduled + Live)) and
        (s.status = Live implies
            after (s.status in Live + Historical)) and
        (s.status = Historical implies
            after (s.status = Historical))
    )
}

assert cachePersistence {
    always (all s: Session |
        s.cached.isTrue implies after (s.cached.isTrue)
    )
}

assert downgradeTerminatesAllStreams {
    always (all a: Account |
        (a.tier = Paid and after (a.tier = Free))
            implies after (no a.activeStreams)
    )
}

assert autoRenewDisabledOnFree {
    always (all a: Account | a.tier = Free implies a.autoRenew.isFalse)
}

// Check assertions in Alloy Analyzer 6.2.0
check noFreeAccountHasLiveStream
    for 6 but 3 Account, 2 Session, 8 steps
check onlyLiveSessionsAreStreamed
    for 6 but 3 Account, 2 Session, 8 steps
check noScheduledSessionCachedOrStreamed
    for 6 but 3 Account, 2 Session, 8 steps
check apiKeysAreGloballyUnique
    for 6 but 3 Account, 2 Session, 8 steps
check revokedKeysNeverReused
    for 6 but 3 Account, 2 Session, 8 steps
check revokedKeysCannotAccessData
    for 6 but 3 Account, 2 Session, 8 steps
check revocationIsMonotonic
    for 6 but 3 Account, 2 Session, 8 steps
check sessionLifecycleIsMonotonic
    for 6 but 3 Account, 2 Session, 8 steps
check cachePersistence
    for 6 but 3 Account, 2 Session, 8 steps
check downgradeTerminatesAllStreams
    for 6 but 3 Account, 2 Session, 8 steps
check autoRenewDisabledOnFree
    for 6 but 3 Account, 2 Session, 8 steps

// ==================== SCENARIO WITNESS PREDICATES ====================

// Scenario 7: remove card -> stream live -> downgrade closes stream
pred scenarioMidStreamDowngrade {
    some a: Account, s: Session |
        a.tier = Paid and a.autoRenew.isTrue and
        a.hasPaymentMethod.isTrue and s.status = Live and
        eventually (
            a.hasPaymentMethod.isFalse and a.tier = Paid and
            a.autoRenew.isTrue and s not in a.activeStreams and
            after eventually (
                s in a.activeStreams and
                after eventually (
                    a.tier = Free and no a.activeStreams and
                    a.hasPaymentMethod.isFalse
                )
            )
        )
}

// Scenario 3 & 1: rotate key -> Live -> stream -> Historical -> cache
pred scenarioKeyRotationAndHistorical {
    some a: Account, s: Session |
        a.tier = Paid and s.status = Scheduled and s.cached.isFalse and
        eventually (
            some a.revokedKeys and s.status = Scheduled and
            after eventually (
                s in a.activeStreams and
                after eventually (
                    s.status = Historical and no a.activeStreams and
                    after eventually (s.cached.isTrue)
                )
            )
        )
}

// Scenario 6: cancel auto-renew -> downgrade (card kept) -> re-upgrade
pred scenarioCancelThenReUpgrade {
    some a: Account |
        a.tier = Paid and a.autoRenew.isTrue and
        a.hasPaymentMethod.isTrue and
        eventually (
            a.tier = Paid and a.autoRenew.isFalse and
            a.hasPaymentMethod.isTrue and
            eventually (
                a.tier = Free and a.autoRenew.isFalse and
                a.hasPaymentMethod.isTrue and
                eventually (
                    a.tier = Paid and a.autoRenew.isTrue and
                    a.hasPaymentMethod.isTrue
                )
            )
        )
}

run scenarioMidStreamDowngrade
    for 2 but 1 Account, 1 Session, 8 steps
run scenarioKeyRotationAndHistorical
    for 2 but 1 Account, 1 Session, 8 steps
run scenarioCancelThenReUpgrade
    for 2 but 1 Account, 1 Session, 8 steps
