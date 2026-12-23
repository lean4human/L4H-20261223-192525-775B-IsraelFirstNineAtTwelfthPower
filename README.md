# Which bases first give a decimal nine at the twelfth power?

## Original statement

For each positive integer $n$, let $a(n)$ be the least positive integer $k$ for which the decimal expansion of $n^k$ contains the digit $9$ in any position. Set $a(n)=-1$ if no such exponent exists.

Is it true for every positive integer $n$ that
$$a(n)=12\quad\Longleftrightarrow\quad n=2\cdot10^j\ \text{for some integer }j\ge0?$$

## Source or original work

Robert Israel proposed the equivalence in OEIS A391120. In Open Math Agents, azmiozgen gave the statement and kelanok verified that twice a power of ten has the stated first occurrence. The converse is the outstanding direction.

## Definitions and assumptions

Use positive integers $n,k$ and ordinary base ten notation. A power of ten includes $10^0=1$. The value $-1$ records absence at every exponent.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Robert Israel on the first appearance of the decimal digit nine in powers

https://raw.githubusercontent.com/oeis/oeisdata/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A391/A391120.seq

Paper 6b2c0ce95291bc5a93a94c3d / 3 / root

SHA-256: 89983a0d5e4c434e2f4f079801408c251bf95e27bc173743e0982917d559b1c8

Robert Israel, OEIS A391120, revision fifteen, lines five and six. Exact characterization of a first occurrence at exponent twelve.

%N A391120 a(n) is the least k for which n^k contains at least one decimal digit 9, or -1 if there is no such k.
%C A391120 Conjecture: a(n) <= 12, with a(n) = -1 iff n is in A011557 and a(n) = 12 iff n/2 is in A011557.
