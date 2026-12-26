# Checker syntax specification

A file is a list of declarations, and everything inside them is one kind of expression. This specification was written by reading `syntax.py` and `check.py`; it is not generated from them, so it must be updated when they change.

## Notation

`::=` means "is made of". `|` separates choices. `[x]` is optional. `{x}` is zero or more. Quoted text is typed literally.

## Tokens

The file must be ASCII. Whitespace separates tokens. A comment runs from `#` to the end of the line.

```
symbol  ::= "->" | "=>" | ":=" | "(" | ")" | "," | ":" | "=" | "|"
name    ::= capital | lower
capital ::= "A".."Z"  "a".."z"  { "a".."z" | "0".."9" | "_" }
lower   ::= "a".."z"  { "a".."z" | "0".."9" | "_" }
```

Reserved words, which cannot be names: `TYPE DEF THEOREM PROOF FUN MATCH CASE WITH END REFL SYM TRANS CONG`. `Prop` and `Type` in an expression always mean the two built-in sorts.

## Grammar

```
file    ::= { decl }
decl    ::= "TYPE" name "=" ctor { "|" ctor }
          | "DEF" name [ params ] ":" expr ":=" body "END"
          | "THEOREM" name [ params ] ":" expr "PROOF" body "END"
ctor    ::= name [ "(" name { "," name } ")" ]
params  ::= "(" binder { "," binder } ")"
binder  ::= name ":" expr

body    ::= match
          | "FUN" "(" binder ")" "=>" body
          | expr
match   ::= "MATCH" name { case } "END"
case    ::= "CASE" name [ names ] [ "WITH" name { "," name } ] ":" body
names   ::= "(" name { "," name } ")"

expr    ::= "FUN" "(" binder ")" "=>" expr
          | "(" binder ")" "->" expr
          | equation [ "->" expr ]
equation::= apply [ "=" apply ]
apply   ::= atom { "(" expr { "," expr } ")" }
atom    ::= "(" expr ")"
          | "Prop" | "Type" | name
          | "REFL" [ "(" expr ")" ]
          | "SYM" "(" expr ")"
          | "TRANS" "(" expr "," expr ")"
          | "CONG" "(" expr "," expr ")"
```

## How to read ambiguous-looking input

- `->` groups to the right: `Aa -> Bb -> Cc` is `Aa -> (Bb -> Cc)`.
- `=` binds tighter than `->`: `a = b -> c = d` is `(a = b) -> (c = d)`.
- `a = b = c` is not allowed.
- `(` followed by a name and `:` starts a named arrow.
- `f(a, b)` and `f(a)(b)` mean the same.
- `FUN` and named arrows extend as far to the right as possible.

## Rules beyond the grammar

A file can match the grammar and still be rejected.

**Names**

- Declare before use. A declaration cannot use itself; recursion is only through `WITH`.
- A name is `capital` if it is a type, a proposition, or a function returning one. Otherwise it is `lower`.
- A local name cannot repeat a visible name. A declaration cannot take a name already used as a local.

**Declarations**

- Constructor fields are names of data types. A type needs at least one constructor with no field of its own type.
- A `THEOREM` must state a proposition. Its proof is never unfolded later.
- A `DEF` is unfolded once it has all its arguments.

**MATCH**

- It appears only as a whole body, a whole case, or the body of such a `FUN`.
- It matches a local value of a data type, with exactly one case per constructor and all its fields named.
- `WITH` names at most one result per field of the matched type.
- Assumptions that depend on the matched value are not visible inside the cases.
- In a `DEF`, it must be the whole body, match a parameter no other parameter depends on, and not be nested.

**Proof forms**

- `=` compares data only, and both sides need the same type.
- Bare `REFL` needs a place where the expected equation is already known.
- The first argument of `CONG` is a function whose result type does not depend on its argument.
