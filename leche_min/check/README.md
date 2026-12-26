# A tiny proof checker: proofs and data in one language

    python3 check.py examples/logic.txt           # every step
    python3 check.py examples/logic.txt --quiet   # verdict only
    python3 test_check.py                         # self test
    python3 test_regressions.py                   # past bugs stay fixed

In the output `---` marks what a rule consumes, `^^^` what it produces, and
`<...>` means "a proof of ... has been checked here".

## Read in this order
1. examples/nat.txt and examples/logic.txt
2. check.py: COMPUTE, THE RULES, DECLARATIONS
3. syntax.py only if curious: reading and printing text

## Language
    TYPE Nat = zero | succ(Nat)                    a data type
    DEF name(x : Aaa) : Bbb := body END            data, function or statement
    THEOREM name(x : Aaa) : statement PROOF body END

    f(a, b)                        use a function (or an implication)
    FUN (x : Aaa) => body          make one (assume x, then prove)
    Aa -> Bb                       functions from Aa to Bb / "Aa implies Bb"
    (x : Aaa) -> Bb                "for all x"
    a = b     REFL     REFL(a)     SYM(p)   TRANS(p, q)   CONG(f, p)
    MATCH a CASE zero: body CASE succ(k) WITH name: body END

Types and statements are Capitalised (2+ letters). Data and proofs are
lowercase. Keywords are ALL CAPS.

## Not here, compared with Lean
and/or/exists/false, data types with parameters, proofs of your own types'
equality beyond REFL/SYM/TRANS/CONG (no general rewriting), tactics, axioms.
It has no consistency proof and has not been compared against Lean.
