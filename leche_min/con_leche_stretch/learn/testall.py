"""Run every chapter's self-test.

    python3 -m learn.testall
"""

from __future__ import annotations

import sys

from learn.core import self_test as test_core
from learn.inductive import self_test as test_inductive
from learn.logic import self_test as test_logic
from learn.nat import self_test as test_nat
from learn.sugar import self_test as test_sugar


def main() -> int:
    test_core()
    test_nat()
    test_logic()
    test_inductive()
    test_sugar()
    print("all chapters: self-test ok")
    return 0


if __name__ == "__main__":
    sys.exit(main())
