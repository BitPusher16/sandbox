#!/usr/bin/env python3
"""python3 test_regressions.py  -- one test for each bug this checker has had.

Every bug so far came from mistaking one name for another.  Arrow names,
(x : A) -> ..., may reuse the name of a DEF, a constructor or another local, and
the checker must still treat them as "some unknown x".
"""
import unittest
import check

PRELUDE = """TYPE Nat = zero | succ(Nat)
TYPE Bool = true | false
DEF one : Nat := succ(zero) END
DEF not(a : Bool) : Bool := MATCH a CASE true: false CASE false: true END END
DEF pred(n : Nat) : Nat := MATCH n CASE zero: zero CASE succ(k): k END END
DEF need(m : Nat, h : m = zero) : Nat := m END
"""


class Regressions(unittest.TestCase):
    def accepted(self, source):
        check.run(PRELUDE + source, lambda s: None)

    def rejected(self, source, reason):
        with self.assertRaises(check.ProofError) as caught:
            check.run(PRELUDE + source, lambda s: None)
        self.assertIn(reason, str(caught.exception))

    # BUG 1: COMPUTE unfolded a local name as if it were the DEF of that name.
    def test_local_name_is_not_unfolded_as_a_def(self):
        self.rejected("THEOREM bad : (one : Nat) -> one = succ(zero) "
                      "PROOF FUN (n : Nat) => REFL END", "types differ")

    def test_def_declared_after_its_name_was_used_locally(self):
        # DEF later must not change what the earlier theorem `trap` says.
        trap = ("THEOREM trap : ((later : Nat) -> later = zero) -> succ(zero) = zero "
                "PROOF FUN (h : (later : Nat) -> later = zero) => h(succ(zero)) END "
                "DEF later : Nat := zero END ")
        self.accepted(trap)
        self.rejected(trap + "THEOREM f : succ(zero) = zero "
                      "PROOF trap(FUN (n : Nat) => REFL) END", "types differ")

    # BUG 2: MATCH treated a local name as the constructor of that name.
    def test_local_name_is_not_a_constant_constructor(self):
        self.rejected("THEOREM bad : (false : Bool) -> not(false) = true "
                      "PROOF FUN (b : Bool) => REFL END", "types differ")

    def test_local_name_is_not_a_constructor_with_fields(self):
        self.rejected("THEOREM bad : (succ : Nat -> Nat) -> pred(succ(zero)) = zero "
                      "PROOF FUN (f : Nat -> Nat) => REFL END", "types differ")

    # BUG 3: the Capital / lowercase rule was not applied to arrow names.
    def test_statement_name_in_an_arrow_must_be_capitalised(self):
        self.rejected("THEOREM t (Bb : Prop) : (aa : Prop) -> Bb -> Bb "
                      "PROOF FUN (Cc : Prop) => FUN (h : Bb) => h END", "Capitalised")

    def test_data_name_in_an_arrow_must_be_lowercase(self):
        self.rejected("DEF Pp : Prop := (Xx : Nat) -> zero = zero END", "lowercase")

    # BUG 4: reusing a local name changed the type of an older local.
    def test_reused_type_name_keeps_old_and_new_apart(self):
        self.rejected("DEF Mixed(Item : Type, x : Item) : Prop := "
                      "(Item : Type) -> (y : Item) -> x = y END", "types differ")

    # BUG 5: a reused DEF name leaked into the types inside the arrow.
    def test_assumption_about_a_local_is_not_about_the_def_value(self):
        self.rejected("DEF Leak : Prop := (one : Nat) -> (h : one = zero) -> "
                      "need(succ(zero), h) = zero END", "types differ")

    # The fixes must not forbid reusing names: these are all correct.
    def test_reusing_names_in_arrows_is_still_allowed(self):
        self.accepted("THEOREM a1 : (one : Nat) -> one = one "
                      "PROOF FUN (n : Nat) => REFL END")
        self.accepted("THEOREM a2 : (false : Bool) -> not(not(false)) = not(not(false)) "
                      "PROOF FUN (b : Bool) => REFL END")
        self.accepted("THEOREM a3 (a : Nat) : (a : Nat) -> a = a "
                      "PROOF FUN (b : Nat) => REFL END")
        self.accepted("DEF Fine : Prop := (one : Nat) -> (h : one = zero) -> "
                      "need(one, h) = zero END")

    def test_reused_name_still_means_the_new_variable(self):
        self.rejected("THEOREM t (a : Nat, h : a = zero) : (a : Nat) -> a = zero "
                      "PROOF FUN (b : Nat) => h END", "types differ")


if __name__ == "__main__":
    unittest.main()
