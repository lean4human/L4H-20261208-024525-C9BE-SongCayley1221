# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sebastian Song’s Problem 10.2: Cayley words avoiding 1221

## Original statement

    Determine the linear-order species of Cayley words avoiding 1221, the middle component of Song's Problem 10.2.
    
    A word of exact rank $k$ on a finite chain of positions uses every rank in $[k]=\{1,\ldots,k\}$. It avoids 1221 if there are no four positions $i<j<r<s$ with $w_i=w_s<w_j=w_r$. The only word of rank zero is the empty word.
    
    For a parent word $v$ of length $p$, let $B_v(t)$ be the largest one-based left endpoint of an equal pair wholly within the first $t$ letters, with value zero when the prefix has no equal pair. Insert a nonempty mask of new minima and raise all the old ranks by one. If $a$ and $b$ are the first and last occupied old gaps, show that the resulting word avoids 1221 exactly when $v$ avoids 1221 and $B_v(b)\le a$. Establish that deletion of the entire minimum fiber and this inverse insertion form a bijection that commutes with increasing relabeling of finite chains.
    
    At an output cut $t$, let $h$ be the number of inserted minima in the prefix. Show that the new profile is the maximum of the relocated value $B_v(t-h)$ and the one-based position of the penultimate minimum in that prefix. Relocation fixes zero, and the minimum contribution is zero for $h<2$.
    
    For each length $n$, exact rank $k$ and profile $d$, let $W_{n,k}(d)$ be the weight given by the following recursion. At rank zero the weight is one for the empty profile at length zero and zero for positive length. At rank $k+1$, sum over positive mask sizes $s\le n$ and profiles $e$ of length $n-s$. Each summand is $W_{n-s,k}(e)$ times the number of size-$s$ masks that pass the gap test for $e$ and send $e$ to $d$. Prove that the weights count the corresponding profile fibers.
    
    Form the formal series with degree-$n$ coefficient $\sum_{k=0}^{n}\sum_d W_{n,k}(d)y^k/n!$. Show that every coefficient of $x^ny^k$ counts the exact-rank avoiders divided by $n!$, and that the specialization $y=1$ gives the ordinary avoidance EGF.

## Source or original work

    Sebastian Song, Length-four pattern avoidance in Cayley permutations via combinatorial species, arXiv:2612.04388v1 (2026), §10.2, Problem 10.2, p. 21, middle component Cay(1221).

## Definitions and assumptions

    Finite linearly ordered position sets, nonnegative lengths and exact ranks, and scattered occurrences preserving equalities and the strict rank comparison. Formal power series are over the rationals, with a polynomial coefficient in the rank variable for the rank-refined series.
