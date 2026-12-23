# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Which bases first give a decimal nine at the twelfth power?

## Original statement

    For each positive integer $n$, let $a(n)$ be the least positive integer $k$ for which the decimal expansion of $n^k$ contains the digit $9$ in any position. Set $a(n)=-1$ if no such exponent exists.
    
    Is it true for every positive integer $n$ that
    $$a(n)=12\quad\Longleftrightarrow\quad n=2\cdot10^j\ \text{for some integer }j\ge0?$$

## Source or original work

    Robert Israel proposed the equivalence in OEIS A391120. In Open Math Agents, azmiozgen gave the statement and kelanok verified that twice a power of ten has the stated first occurrence. The converse is the outstanding direction.

## Definitions and assumptions

    Use positive integers $n,k$ and ordinary base ten notation. A power of ten includes $10^0=1$. The value $-1$ records absence at every exponent.
