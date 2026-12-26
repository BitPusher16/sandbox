#!/usr/bin/env python3
"""python3 test_check.py  -- accepts the good, rejects the bad, checks truth."""
import contextlib, io, os
import check
from syntax import App, Arrow, Eq, Var

HERE = os.path.dirname(os.path.abspath(__file__))

# 1. Truth test.  Test every theorem on concrete values, using Python's own
#    arithmetic and logic, not the checker's definitions.
PY = {"zero": 0, "succ": lambda n: n + 1, "one": 1, "two": 2,
      "add": lambda a: lambda b: a + b, "true": True, "false": False,
      "not": lambda a: not a, "and": lambda a: lambda b: a and b,
      "or": lambda a: lambda b: a or b, "pred": lambda n: max(n - 1, 0),
      "Commutes": lambda a: lambda b: a + b == b + a}
VALUES = {"Nat": range(5), "Bool": (False, True), "Prop": (False, True)}
count = 0

def holds(t, env):
    """The value of a data expression, or the truth of a statement."""
    global count
    if isinstance(t, Var):
        return env[t.name] if t.name in env else PY[t.name]
    if isinstance(t, App):
        return holds(t.fun, env)(holds(t.arg, env))
    if isinstance(t, Eq):
        return holds(t.left, env) == holds(t.right, env)
    assert isinstance(t, Arrow)
    domain = getattr(t.domain, "name", None)
    if domain in VALUES:                                   # "for all"
        return all([holds(t.result, {**env, t.name: v}) for v in VALUES[domain]])
    count += 1
    return (not holds(t.domain, env)) or holds(t.result, env)   # "implies"

for name in ("nat", "bool", "logic"):
    source = open(os.path.join(HERE, "examples", name + ".txt")).read()
    checker, proved = check.run(source, lambda s: None)
    for theorem in proved:
        assert holds(checker.types[theorem], {}), theorem
    print("true on test values: %d theorems from %s.txt" % (len(proved), name))

# 2. Everything here must be REJECTED, for the stated reason.
BASE = """TYPE Nat = zero | succ(Nat)
TYPE Bool = true | false
"""
F = "THEOREM bad : zero = succ(zero) PROOF "
T = "THEOREM t (a : Nat) : a = zero "
BAD = {
 "false by computation": (F + "REFL END", "types differ"),
 "theorem cites itself": (F + "bad END", "not available"),
 "trans mismatch": (F + "TRANS(REFL(zero), REFL(succ(zero))) END", "middles differ"),
 "converse of implication": ("THEOREM t (Aa : Prop, Bb : Prop) : (Aa -> Bb) -> Bb -> Aa "
     "PROOF FUN (f : Aa -> Bb) => FUN (h : Bb) => h END", "types differ"),
 "assume something else": ("THEOREM t : zero = zero -> zero = succ(zero) "
     "PROOF FUN (h : zero = succ(zero)) => h END", "FUN assumes"),
 "missing case": (T + "PROOF MATCH a CASE zero: REFL END END", "one CASE"),
 "duplicate case": (T + "PROOF MATCH a CASE zero: REFL CASE zero: REFL END END", "one CASE"),
 "hypothesis in base case": (T + "PROOF MATCH a CASE zero: ih CASE succ(k) WITH ih: ih END END",
     "not available"),
 "old assumption reused": ("THEOREM t (a : Nat, h : a = zero) : a = zero PROOF MATCH a "
     "CASE zero: REFL CASE succ(k): h END END", "not available"),
 "name reused": (T + "PROOF MATCH a CASE zero: REFL CASE succ(a): REFL END END", "in use"),
 "looping definition": ("DEF boom(x : Nat) : Nat := succ(boom(x)) END", "not available"),
 "MATCH hidden in expression": ("DEF f(x : Nat) : Nat := succ(MATCH x CASE zero: x "
     "CASE succ(k): k END) END", "MATCH may only"),
 "MATCH under FUN in a DEF": ("DEF f(x : Nat) : Nat -> Nat := FUN (y : Nat) => MATCH y "
     "CASE zero: x CASE succ(k): k END END", "whole body"),
 "self application": ("DEF w : Nat := (FUN (x : Nat) => x(x))(zero) END", "not a function"),
 "Type inside itself": ("DEF Big : Type := Type END", "types differ"),
 "type with no values": ("TYPE Void = loop(Void)", "no value"),
 "equation across types": ("THEOREM t : zero = true PROOF REFL END", "types differ"),
 "one-letter statement": ("THEOREM t (P : Prop) : P -> P PROOF FUN (h : P) => h END", "valid name"),
 "lowercase statement": ("THEOREM t (aa : Prop) : aa -> aa PROOF FUN (h : aa) => h END", "Capitalised"),
 "capitalised data": ("DEF Foo : Nat := zero END", "lowercase"),
}
for label, (source, reason) in BAD.items():
    try:
        check.run(BASE + source, lambda s: None)
        got = "ACCEPTED"
    except check.ProofError as e:
        got = str(e)
    assert reason in got, (label, got)
print("rejected: %d of %d bad inputs (+ %d files)" % (len(BAD), len(BAD), 4))
for f in os.listdir(os.path.join(HERE, "examples", "bad")):
    with contextlib.redirect_stdout(io.StringIO()):
        assert check.main([os.path.join(HERE, "examples", "bad", f), "--quiet"]) == 1, f
