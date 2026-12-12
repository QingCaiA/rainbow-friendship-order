# Rainbow friendship graphs with prescribed colour counts

**QingCaiA · Research note · 12 December 2026**
Mathematical development, exposition and Lean formalization with OpenAI Codex. [Declarations](CLAIMS.md) · [Prior work](PRIORITY.md) · [Reproduction](README.md)

## 1. Result

Write $F_t$ for $t$ triangles sharing one vertex and otherwise disjoint. All $3t$ edges must have distinct colours, including edges of different triangles. Copies need not be induced. Write $g(H,k)$ for the least $N$ such that at **every** $n\ge N$, **every** ordered $k$-tuple of nonnegative integers of sum $\binom n2$ is realized by some colouring of $K_n$ avoiding a rainbow $H$. If there is no such $N$, the value is infinite. This is [Wu and Yan, Definition 1.3](https://arxiv.org/pdf/2309.05606v1#page=2).

**Theorem.** For every fixed integer $t\ge1$ there is a positive integer $L_t$ such that for all sufficiently large integers $k$,

$$
\frac{1}{L_t}\sqrt{\frac{k^3}{\ln k}} < g(F_t,k)
\le 801\sqrt{\frac{k^3}{\ln k}}.
$$

The improvement over the [previous windmill bound](https://github.com/QingCaiA/rainbow-windmill-budgets/tree/45f0090aa2c9331c2f289942dd245c82855d8043) concerns the lower order for $t\ge3$. We use the earlier upper construction. [Order.lean](Rainbow/Order.lean) also checks degeneracy two for the full family.

### Finite estimate

Let $S$ be a complete graph's vertex set, $n=|S|$, and $B$ a set of small colours. Suppose $1\le b\le A\le b^2$ are integers, $n^2\le b^3$, all colours have at most $A$ edges, and those in $B$ have at most $b$ edges each. We count **ordered** pairs inside the proof. If the colouring avoids a rainbow $F_t$, then the ordered mass of small edges satisfies

$$
M_B\le R_q b^2+ T_q A(1+\ln n),\qquad q=5t+13.
$$

Here $R_q,T_q$ are `quadratic q` and `logarithmic q` in [MassBound.lean](Rainbow/MassBound.lean). For $n=0$ the mass is zero, and Lean sets $\log 0=0$. The previous multi-blade estimate needed $An\le b^3$. We remove that condition by comparing each vertex with sources in every range of star sizes. Constants hidden below depend only on $q$.

## 2. Lists and stars

At each $w$ take a maximal collection of rainbow triangles through $w$ disjoint in outer vertices and in colours. There are fewer than $t$ of them. Every rainbow triangle through $w$ meets their marks. A shared outer vertex also gives a shared spoke colour. Thus one can give each $w$ a list $D_w$ of at most $q-1$ colours meeting every rainbow triangle through $w$. This uses the earlier [marking argument](Rainbow/Windmill.lean).

Write $d_i(w)$ for the number of neighbours of $w$ of colour $i$. If $i,j\notin D_w$ are different, all edges between their two neighbourhoods have colours in $\{i,j\}\cup D_w$. Otherwise a rainbow triangle at $w$ would miss its list. Consequently at most one unlisted colour can have degree greater than $(4q+8)b$, since the two neighbourhood sizes would have product exceeding $2(q+2)A$. Add that colour if present. From now on $|D_w|\le q$ and each remaining unlisted colour has degree at most $(4q+8)b$.

We need three consequences.

* **Sparse rows.** If every colour in a palette has maximum degree at most $s\ge b$ within a vertex set, each vertex there has degree at most $2qs$ in the palette. Discard the at most $qs$ neighbours on listed spokes. For the remaining $a$ neighbours, at most $as$ ordered pairs have the same spoke colour, and at most $2as$ have a joining edge matching a spoke. Other joining edges use the list. Thus $a^2\le3as+2qA$ and $a\le qs$. In particular the small degree is at most $2qb$. See [SmallRow.lean](Rainbow/SmallRow.lean).
* **Degree above a variable cutoff.** For $L\ge b$, the neighbours reached by unlisted colours of degree greater than $A/L$ total at most $(8q+16)L$. If there are $a$ neighbours and $j$ colours, then $jA\le La$. Joining edges between classes use those colours or $D_w$, and pairs in the same class contribute at most $(4q+8)La$. Hence $a^2\le(4q+8)La+2A(j+q)$, which suffices since $A\le L^2$. See [Medium.lean](Rainbow/Medium.lean).
* **Height.** Set $h_v=\max_i|\{y\ne v:c(v,y)=i,\ i\notin D_y\}|$, with empty maximum zero. Any set $X$ on which $h_v\le L$ has size at most $(100q)^2L$ for $L\ge b$. Indeed at most $q|X|/L$ colours are listed more than $L$ times in $X$. All other colours have degree at most $2L$ in $X$, so apply the sparse row estimate to them. The exceptional colours use at most $2Aq|X|/L$ ordered pairs. Counting all pairs proves the bound. See [Rank.lean](Rainbow/Rank.lean).

## 3. Retained targets and their multiplicities

Orient each small edge towards every endpoint that does not list its colour. Count a small edge listed at both ends separately. For a small colour on $a$ lists the latter ordered mass is at most $\min(a^2,2b)$. By $n^2\le b^3$ this is at most $2b^2 a/n$ for $n>0$. Sum over colours using $\sum a\le qn$. The [inherited covering inequality](Rainbow/Double.lean) bounds $M_B$ by this double count plus twice the outgoing count.

Let $d=100q^2 b$. Sources $v$ with $h_v<d$ cost $O(b^2)$ in total by the height and row bounds. Also remove small colours on more than $b/(100q^2)$ lists in $S$. Their total ordered mass is $O(n)=O(b^2)$. For any other source choose a maximum star of colour $r_v$ with leaf set $R$ as in the height definition. In particular $r_v$ is absent from every leaf's list and $r_v\notin B$.

For a remaining target $u$ of $v$, put $a=c(v,u)$. Retain $u$ in $U_v$ exactly when $r_v\in D_u$. The number $\ell_v$ rejected at this step satisfies

$$
h_v\ell_v\le 4(10q^2+1)A.
$$

To see this, call a colour frequent if on more than $|R|/(10q)$ lists in $R$. There are at most $10q^2$ such colours. For a rejected $u$, exclude from $R$ the leaves listing $a$, small neighbours of $u$, and leaves listing an infrequent colour from $D_u$. These cost at most $b$, $2qb$ and $|R|/10$, respectively. For any other leaf $y$, if $c(u,y)$ is neither $r_v$ nor frequent, the triangle is rainbow and lists at $u,y$ both require $c(u,y)$, a contradiction. Thus at least half the leaves use a common palette of size at most $10q^2+1$ towards each rejected target. Count these ordered pairs using the cap $A$. See [Screen.lean](Rainbow/Screen.lean) and [Prune.lean](Rainbow/Prune.lean).

Partition the remaining sources into bands $X_L=\{v:L\le h_v<2L\}$ starting at $L=d$ and doubling. The number $p$ used is at most $4(1+\ln n)$ by [Bands.lean](Rainbow/Bands.lean). As $|X_L|=O(L)$, the total rejection cost is $O(pA)$. Take $U_v=\varnothing$ below $d$. Define

$$
z_v=|U_v|,\quad Z=\sum_v z_v,\quad
m_X(u)=|\{v\in X:u\in U_v\}|,\quad m(u)=m_S(u).
$$

Thus $z_v\le 2qb$ and $\sum_u m(u)=Z$. Each source counted by $m_{X_L}(u)$ has at least $L$ edges in colours of $D_u$. Different sources give different ordered pairs. Hence

$$
L m_{X_L}(u)\le2qA,\qquad b m(u)\le2qA.
$$

These two inequalities in [Loads.lean](Rainbow/Loads.lean) will be used at different scales.

## 4. Compare a band with one vertex

For $u\in S$ put

$$
\begin{aligned}
P_u &= \{w\ne u:c(w,u)\in D_u,\ d_{c(w,u)}(w)>b\},\\
O_u &= \{w\ne u:c(w,u)\in D_w\setminus D_u,\ c(w,u)\notin B\}.
\end{aligned}
$$

Call $u$ an observer of $O_u$. Write $z(T)=\sum_{w\in T}z_w$. Since $z_w\le2qb$, each $w\in P_u$ can be charged to its row of edges of colours in $D_u$, at cost at most $2q$ per edge. Thus $z(P_u)\le 4q^2A$.

Fix $w$ and $X=X_L$. The [band row estimate](Rainbow/Row.lean) is

$$
\sum_{\substack{v\in X,\ v\ne w \\ c(w,v)\notin D_w\cup B}} z_v
\le C_q A + \sum_{u\in S,\ w\in E_u} m_X(u).
\tag{1}
$$

For arbitrary $w$ take $E_u=P_u\cup O_u$. When $h_w\le2L$ we can take just $P_u$.

Indeed, count pairs $(v,u)$ on the left with $u\in U_v$. Set $r=c(w,v)$, $a=c(v,u)$ and $e=c(w,u)$. The small colours $a\in D_w$ account for at most $2qb$ pairs. Put the following vertices $u$ into a common set, depending on $w,L$.

* Include $w$, all small neighbours of $w$ and all neighbours reached in unlisted colours of degree greater than $A/L$.
* For each colour listed at $w$, include its neighbours if its degree is at most $b$. For larger degree, when $h_w\le2L$, include its neighbours that do not list that colour.

By Section 2 the set has size at most $(13q+17)L$, hence contributes $O(A)$ by the bound on $m_X$. Outside this set, a listed $e$ of degree greater than $b$ either puts $w$ into $P_u$, or into $O_u$ if the second exclusion did not already apply. In the remaining case $e\notin D_w\cup B$ and $L d_e(w)\le A$. The triangle would miss $D_w$ if rainbow. Both $r$ and $e$ differ from the small colour $a$, so $e=r$. This costs at most $A/L$ targets per source, hence $O(A)$ for the band.

The restriction $r\notin B$ matters here. Otherwise $r=a$ would be another possibility. The next step accounts for small joining edges explicitly.

## 5. Two quadratic bounds

For lists $F_w$ let $Q_F(T)$ be the sum of $z_w z_v$ over ordered pairs in $T^2$ which are diagonal or have $c(w,v)\in F_w\cap F_v$. Use $D^+_w=D_w\cup B$. These enlarged sets need no size bound. In what follows $C$ may increase by a factor depending only on $q$.

For the original lists, $Q_D(S)\le Cb^2 Z$. The diagonal costs at most $2qbZ$. If the total weight listing a colour is $s$, its non-diagonal contribution is at most $\min(s^2,2A(2qb)^2)\le Cb^2s$, using $A\le b^2$. Sum using $\sum s\le qZ$.

Each off-diagonal pair outside this double count has an orientation unlisted at its first vertex. For the global estimate we set aside all such small joining edges, of weight at most $(2qb)^2Z$ by the small degree bound. Multiply (1) by $z_w$, sum over $w$ and over the bands, and allow a factor two for the two orientations. Since $\sum_L m_{X_L}(u)=m(u)$, the contribution involving $P_u$ is bounded by $C A Z$ in total. With $t_u=z(O_u)$ this gives [Cross.lean](Rainbow/Cross.lean)

$$
Z^2\le C b^2Z+C(p+1)AZ + 2\sum_u m(u)t_u.
\tag{2}
$$

A different use of (1) gives, simultaneously for every $T\subseteq S$,

$$
z(T)^2\le p Q_{D^+}(T)+C p A Z.
\tag{3}
$$

In a single band restrict both endpoints to $X_L\cap T$. The above orientation argument with $D^+$ now uses $E_u=P_u$ alone. The extra charge is at most $\sum_u m_{X_L}(u)z(P_u)\le CA z(X_L)$. Hence the square of the weight in this intersection is at most $Q_{D^+}(X_L\cap T)+CAz(X_L)$. Sum these bounds and apply Cauchy–Schwarz across the $p$ bands. Below the first band the weight is zero. See [Energy.lean](Rainbow/Energy.lean) and [Local.lean](Rainbow/Local.lean).

## 6. Average over the observers

The large term $Q_{D^+}$ in (3) can be controlled on the sets $O_u$ with their particular multiplicities. If $Z<b^2$ we are done. Otherwise

$$
\sum_u m(u)Q_{D^+}(O_u)\le C A Z^2 .
\tag{4}
$$

Here is the argument in [Observer.lean](Rainbow/Observer.lean). At fixed $u$ the diagonal costs at most $2qb Z$. Pairs joined in colours of $D_u$ cost at most $2qA(2qb)^2$. After weighting by $m(u)$ and summing, both fit (4) since $b\le A$ and $b^2\le Z$.

Take any remaining pair $w,v$ in this double count. The colours $c(w,u),c(v,u)$ are outside $D_u$ and outside $B$, and listed at their respective outer endpoints. The triangle cannot be rainbow since its joining edge also misses $D_u$. If the spokes agree, each spoke colour is on the opposite endpoint's list. If a spoke equals the joining colour, then the joining colour is outside $B$, so double membership in $D^+$ gives the same conclusion for that spoke. Thus one of $c(v,u)\in D_w$, $c(w,u)\in D_v$ must hold.

For the first alternative sum over all $u$ before restricting their multiplicities. At fixed $w$ there are at most $2qA$ ordered pairs $(u,v)$ in colours of $D_w$. Each costs at most $z_w(2qb)$, and $m(u)\le2qA/b$. Including the reverse alternative gives $O(A^2 Z)$, which fits (4) since $A\le b^2\le Z$.

Now use (3) on $O_u$ and (4) to get $\sum_u m(u)t_u^2\le C(p+1)A Z^2$. Multiply (2) by $2Z$ and use $4Zt_u\le Z^2+4t_u^2$. The $Z^2$ term sums with weights $m$ to $Z^3$, leaving one $Z^3$ on the left. Dividing by $Z^2$ gives $Z\le C(b^2+(p+1)A)$. This is [Finish.lean](Rainbow/Finish.lean). Adding the discarded targets and the one-time costs proves the finite estimate. The bands enter linearly in both (2) and (3). The averaging step adds these errors without multiplying their logarithmic factors.

## 7. Forcing vector and least threshold

For any fixed positive number of blades use the finite coefficients $R=R_q$, $T=T_q$. The strengthened [budget construction](Rainbow/Budget.lean) uses $P=18R+1$, $L_t=24P(3T+1)$ and

$$
n=\left\lfloor\sqrt{k^3/\ln k}/L_t\right\rfloor,\quad
b=\lfloor k/P\rfloor,\quad A=\lfloor n^2/k\rfloor+1 .
$$

Give $\lfloor k/2\rfloor$ labels exactly $b$ edges each. Divide the remainder as evenly as possible among the others. For sufficiently large $k$ the proof checks $n\ge2k$, $b\le A\le b^2$, $n^2\le b^3$ and all integer caps. For the host condition use $k\le2Pb$ and $\ln k\ge8P^3$. The small **undirected** total alone exceeds $R b^2+T A(1+\ln n)$, which even bounds the **ordered** mass in an avoiding colouring. The vector admits a symmetric realization by [AnyBudget.lean](Rainbow/AnyBudget.lean), and every realization forces a rainbow $F_t$.

Thus any eventual threshold must exceed that one bad order. The known upper construction [by cuts](Rainbow/Upper.lean) gives every distribution at every order at least $\lceil800\sqrt{k^3/\ln k}\rceil$ with no rainbow cycle. The [realization](Rainbow/Realize.lean) and the triangle inside the windmill suffice. Taking the least eligible integer and handling both roundings yields the stated theorem without a monotonicity claim at individual orders.

[Proof map](CLAIMS.md) · [Prior work](PRIORITY.md) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
