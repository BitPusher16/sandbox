# Writing proofs: a tutorial from the ground up

A proof is an argument that a computer can check one small step at a time. This tutorial teaches you to write such arguments for this checker. You need no math beyond counting.

## Before you start

Put `check.py` and `syntax.py` in one folder. You need Python 3.10 or newer. Type the examples into a text file, say `mine.txt`, adding each new piece at the bottom, and run:

```
python3 check.py mine.txt
```

Add `--quiet` to see only whether it passed. Files must be plain ASCII. A `#` starts a comment.

## 1. Things and their types

Everything has a **type**, which says what kind of thing it is. You can invent a type by listing its possible values:

```
TYPE Light = red | amber | green
```

Read this as: a `Light` is `red`, `amber` or `green`, and nothing else. We write `red : Light`, meaning “red is a Light”.

Names of types start with one capital letter and have at least two letters. Names of values are all lowercase. Words in ALL CAPS belong to the checker.

A **function** takes a value and gives back a value. `MATCH` says what to give back in each case:

```
DEF next(a : Light) : Light :=
  MATCH a
    CASE red: green
    CASE green: amber
    CASE amber: red
  END
END
```

So `next(red)` is `green`.

## 2. Your first proof

A **proposition** is a claim, such as `next(red) = green`. A **theorem** is a proposition together with a proof of it.

```
THEOREM after_red : next(red) = green
PROOF REFL END
```

`REFL` means “both sides are the same thing”. The checker first works out each side using your definitions, then confirms they match. It works for longer chains too:

```
THEOREM two_steps : next(next(red)) = amber
PROOF REFL END
```

## 3. Reading the output

There are two lines. **GOAL** is what you want to prove. **PROOF** is what you wrote. Rules change one piece at a time until the two lines are identical. Here is one step:

```
step 1, RULE compute-match: definition of next, CASE red
  here:  next(red)  becomes  green
  GOAL  before  <next(next(red)) = amber>
                      ---------
  GOAL  after   <next(green) = amber>
                      ^^^^^
```

`---` marks what is about to change and `^^^` marks what changed. Angle brackets hold a proposition: on the GOAL line it is what you want, on the PROOF line it is what you have established. After two more steps both lines read `<amber = amber>`.

## 4. Checking every case

Now a claim about **any** light. `(a : Light)` means “let `a` be some light, we don’t know which”.

```
THEOREM full_cycle (a : Light) : next(next(next(a))) = a
PROOF
  MATCH a
    CASE red: REFL
    CASE amber: REFL
    CASE green: REFL
  END
END
```

`REFL` alone would fail: with `a` unknown, `next(a)` cannot be worked out. `MATCH` tries every possible value. There must be exactly one `CASE` for each.

## 5. Endlessly many values

```
TYPE Nat = zero | succ(Nat)
```

A `Nat` (natural number) is `zero`, or `succ` of another `Nat`, meaning “the next one”. So `succ(zero)` is 1 and `succ(succ(zero))` is 2.

Adding can be described by looking at the second number:

```
DEF add(x : Nat, y : Nat) : Nat :=
  MATCH y
    CASE zero: x
    CASE succ(k) WITH sum: succ(sum)
  END
END
```

Adding zero gives `x`. To add `succ(k)`, first add `k`, call that `sum`, then take the next number. `WITH sum` names the answer for the smaller number.

`add(a, zero) = a` follows directly from the first case:

```
THEOREM add_zero (a : Nat) : add(a, zero) = a
PROOF REFL END
```

The mirror image, `add(zero, a) = a`, does not, because `add` looks at its second number and `a` is unknown. You cannot list every number, but you can do this:

```
THEOREM zero_add (a : Nat) : add(zero, a) = a
PROOF
  MATCH a
    CASE zero: REFL
    CASE succ(k) WITH ih: CONG(succ, ih)
  END
END
```

This is **induction**. Prove it for `zero`. Then, assuming it holds for `k`, prove it for `succ(k)`. Every number is reached by starting at zero and stepping up, so this covers them all.

- `ih` is the assumption: `add(zero, k) = k`.
- The goal for this case is `add(zero, succ(k)) = succ(k)`, which works out to `succ(add(zero, k)) = succ(k)`.
- `CONG(succ, ih)` puts `succ` on both sides of `ih`, giving exactly that.

## 6. Building on what you proved

A proved theorem can be used by name. Give it values for its variables: `zero_add(a)` is a proof of `add(zero, a) = a`.

| You write | If you have | You get |
| --- | --- | --- |
| `REFL(a)` | a value `a` | `a = a` |
| `SYM(p)` | `p` proves `a = b` | `b = a` |
| `TRANS(p, q)` | `a = b` and `b = c` | `a = c` |
| `CONG(f, p)` | a function `f` and `a = b` | `f(a) = f(b)` |

```
THEOREM back_to_start (a : Nat) : a = add(zero, a)
PROOF SYM(zero_add(a)) END

THEOREM add_zero_twice (a : Nat) : add(zero, add(a, zero)) = a
PROOF TRANS(zero_add(add(a, zero)), add_zero(a)) END
```

## 7. If this, then that

`Aa -> Bb` reads “if `Aa` then `Bb`”. A proof of it is a function: hand it a proof of `Aa`, and it hands back a proof of `Bb`. You write that function with `FUN`, which reads “suppose we have”.

```
THEOREM keep (Aa : Prop) : Aa -> Aa
PROOF FUN (ha : Aa) => ha END
```

`Aa : Prop` means `Aa` is any proposition at all. The proof says: suppose `ha` proves `Aa`; then `ha` proves `Aa`.

Using an “if ... then” looks like using a function:

```
THEOREM use (Aa : Prop, Bb : Prop) : (Aa -> Bb) -> Aa -> Bb
PROOF FUN (f : Aa -> Bb) => FUN (ha : Aa) => f(ha) END
```

You can mix this with equations:

```
THEOREM add_same (a : Nat, b : Nat) : a = b -> add(zero, a) = b
PROOF FUN (h : a = b) => TRANS(zero_add(a), h) END
```

## 8. When a proof fails

```
THEOREM oops : zero = succ(zero)
PROOF REFL END
```

The checker answers:

```
ERROR line 3, column 7: types differ
    wanted  zero = succ(zero)
    got     zero = zero
```

`wanted` is your goal and `got` is what your proof really shows. A proof’s **type** is the proposition it proves, which is why the message says “types”.

| Message | What to check |
| --- | --- |
| types differ | Compare `wanted` with `got`. Do you need `SYM` or `MATCH`? |
| not available | Spelling, or something used before it is declared |
| already in use | Pick a different name |
| need exactly one CASE | A case is missing or repeated |
| should be Capitalised / lowercase | Capitals for types and propositions only |

## 9. Practice

Try each before reading the answer.

1. `(a : Light) : next(next(next(next(a)))) = next(a)`
2. `(a : Nat) : add(succ(zero), a) = succ(a)`
3. `(Aa : Prop, Bb : Prop, Cc : Prop) : (Aa -> Bb) -> (Bb -> Cc) -> Aa -> Cc`

## Answers

```
THEOREM three_more (a : Light) : next(next(next(next(a)))) = next(a)
PROOF
  MATCH a CASE red: REFL CASE amber: REFL CASE green: REFL END
END

THEOREM one_add (a : Nat) : add(succ(zero), a) = succ(a)
PROOF
  MATCH a
    CASE zero: REFL
    CASE succ(k) WITH ih: CONG(succ, ih)
  END
END

THEOREM chain (Aa : Prop, Bb : Prop, Cc : Prop) : (Aa -> Bb) -> (Bb -> Cc) -> Aa -> Cc
PROOF FUN (f : Aa -> Bb) => FUN (g : Bb -> Cc) => FUN (ha : Aa) => g(f(ha)) END
```

## Background: types, sorts, universes and propositions

Every expression has a type. We write `x : T` to say that `x` is a member of `T`. Types are expressions too, so they have types of their own, and this makes chains:

```
zero : Nat       : Type : Type 1 : ...
REFL : zero = zero : Prop : Type : Type 1 : ...
```

The second line reads: `REFL` is a proof of `zero = zero`, which is a proposition, which belongs to `Prop`, which belongs to `Type`. Notice that `Nat` and `Prop` are both members of `Type`.

| Word | Meaning | Examples |
| --- | --- | --- |
| type | anything that can stand to the right of a colon, so it can have members | `Nat`, `zero = zero`, `Prop` |
| sort | a type whose members are themselves types | `Prop`, `Type`, `Type 1` |
| universe | another word for sort | the same |
| proposition | a claim; a type that belongs to `Prop` | `zero = zero` |
| proof | a member of a proposition | `REFL` |

### Prop and a proposition are different things

`zero = zero` is one particular claim. `Prop` is the type of all claims. It claims nothing itself, so there is nothing about it to prove. The difference is the same as between `zero` and `Nat`. People often say “a prop” to mean a proposition, which is where the confusion starts.

A proposition does not have to be true. `zero = succ(zero)` belongs to `Prop` and has no proof.

Likewise, “a type” in general is different from `Type`, which is one particular sort.

### Two rules

1. **Sorts stack.** `Prop : Type : Type 1 : Type 2`, and so on. No sort is a member of itself, because allowing that would let you prove false claims.
2. **Arrows.** Look at what comes after the arrow in `(x : Aaa) -> Bbb`. If `Bbb` is a proposition, the whole arrow is a proposition. Otherwise the arrow belongs to the higher of the two sorts that `Aaa` and `Bbb` belong to.

So `Nat -> Nat` belongs to `Type`, `(x : Nat) -> x = x` belongs to `Prop`, and `(Item : Type) -> Item -> Item` belongs to `Type 1`.

### Where this checker differs from Lean

- The chain stops early. What Lean calls `Type 1` appears in messages as `(bigger than Type)`. You cannot write it, and nothing is above it.
- Lean treats any two proofs of the same proposition as equal, and so generally does not let you inspect a proof to compute data. This checker has no rules for either.
