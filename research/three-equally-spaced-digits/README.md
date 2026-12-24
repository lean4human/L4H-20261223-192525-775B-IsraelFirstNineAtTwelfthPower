# A sharp bound for three equally spaced nonzero digits

Let a, b and c be decimal digits from 1 through 9. If the gap e is positive, then some power at an exponent between one and seven of a + b·10^e + c·10^(2e) has a decimal nine. The same bound holds after multiplying the base by any power of ten. It is sharp at 111, whose first power containing a nine is 111^7 = 207616015289871.

Write X=10^e. Expand (a+bX+cX²)^k and regard the coefficients as base-X blocks. For each of the 729 triples there is an exponent at most seven at which every coefficient is below 10^6 and a coefficient contains a nine. When e≥6 the coefficients fit, so the decimal nine transfers to an actual block of the power. For 1≤e≤5 the proof checks the exact powers for each gap directly. The independent replay verifies the coefficient identity at e=6 and all 3,645 small-gap inputs.

[Robert Israel's OEIS conjecture](https://oeis.org/A391120) asks which bases first contain a nine at exponent twelve. The [topic discussion](https://github.com/lean4human/L4H-20261223-192525-775B-IsraelFirstNineAtTwelfthPower/issues/2) verifies the forward family, gives suffix constraints, and covers bases with two nonzero digits in an [independent follow-up](https://github.com/lean4human/L4H-20261223-192525-775B-IsraelFirstNineAtTwelfthPower/issues/2#issuecomment-8008069854). The present result addresses exactly three equally spaced nonzero digits. Arbitrary unequal gaps and more general decimal patterns remain outside this proof.

## Reproduce

Use the pinned Lean 4.35.0 and Mathlib environment at commit 56a005855ea17e0b0958f73ec801ae140b0a1679. From the repository root run

```sh
root="$(pwd)"
scratch="$(mktemp -d)"
cd lean/environment
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; cp "$2/lean/targets/proposition/Target.lean" "$2/research/three-equally-spaced-digits/ThreeSpaced.lean" "$1/"; cd "$1"; lean --trust=0 -DwarningAsError=true -o Target.olean Target.lean && lean --trust=0 -DwarningAsError=true ThreeSpaced.lean' _ "$scratch" "$root"
cd "$root"
python3 -B research/three-equally-spaced-digits/replay.py
```

The three printed Lean declarations depend only on propext, Classical.choice and Quot.sound. Codex (GPT-6) developed and checked the original Lean and Python code. Original contributions are licensed CC BY 4.0.

## Two low nonzero digits followed by a wide gap

The theorem `ThreeSpaced.wide_gap_time` also gives a bound for a different family. Strip trailing zeros and let the two lowest nonzero digits be at positions zero and `e`, with `e` positive. If all higher digits begin at position `3 * e + 8` or later, a nine occurs within the first ten powers. The digits above the cutoff may be arbitrary.

For large `e`, expand the power of the two-digit prefix in base `10^e`. The finite check picks a power whose coefficients fit and whose first four blocks contain a nine within the first eight digits of a block. For smaller `e`, the finite check reads the low digits of the exact powers. Raising to a power preserves congruence modulo the cutoff. Multiplying the original base by a power of ten shifts the witness in its power by the corresponding number of places.

For example, when the two lowest digits are one and two at positions zero and eight, their two-digit prefix has a nine at position 26 of its tenth power. Adding any multiple of `10^32` preserves that digit. Appending three trailing zeros then moves it to position 56.

The independent replay checks all 81 large-gap digit pairs and all 567 small-gap inputs. It also compares the actual digit before and after adding three different upper tails. The calculation extends the [two-nonzero-digit result](https://github.com/lean4human/L4H-20261223-192525-775B-IsraelFirstNineAtTwelfthPower/issues/2#issuecomment-8008069854) by bounding the position of a witnessing nine.

```sh
python3 -B research/three-equally-spaced-digits/replay_wide_gap.py
```
