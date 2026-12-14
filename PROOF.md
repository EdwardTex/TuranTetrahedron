# How the certificates imply the bounds

This note explains the reduction to integer arithmetic. The [Chinese note](20261214_TuranDense.md) includes the filter tables and more details of the experiments.

## 1. The finite extremum

Let $H$ be a finite tetrahedron-free 3-graph. Write $E(i,j,k)$ for its symmetric edge indicator, with value zero at repetitions. Choose a probability vector $x$ maximizing

$$
F(x)=\sum_{i,j,k} E(i,j,k)x_ix_jx_k,
\qquad q=F(x).
$$

Compactness gives a maximizer. At positive coordinates, transferring weight in either direction between $i$ and $j$ gives $d_i=d_j$, where $d_i=\sum_{j,k} E(i,j,k)x_jx_k$. Their weighted average is $q$, so $d_i=q$ throughout the support.

Draw seven independent samples from $x$ with replacement. The induced system on the seven positions is tetrahedron-free. Four positions forming a tetrahedron would have distinct images because an edge cannot contain equal samples. Their images would give a tetrahedron in $H$.

For any bound $q\le U$ valid for all such $H$, evaluating $F$ at the uniform distribution yields $6e(H)/n^3\le U$. The factor $n(n-1)(n-2)/n^3$ tends to one, giving the claimed asymptotic density bound.

## 2. Three contributions to a row

For each seven-position system $g$, let $C_g=N_g/D$ be the upstream coefficient with the supplied integer factors and stationarity multiplier. Here $D=5040\cdot 8000000^2$. The [upstream model](https://arxiv.org/pdf/2609.27495v2) combines edge density, flag squares and a scalar multiple of the degree-stationarity expression. The squares have nonnegative expectation by conditioning on the roots and sampling two independent extensions. The expected stationarity term vanishes since $q^2=\sum_i x_i d_i^2$. Thus $\mathbb E C_g\ge q$.

Choose a five-subset $S$ of the seven positions and a distinguished position $i\in S$. There are 105 choices. Let $a$ indicate an edge on $i$ and the two positions outside $S$. Select an integer $w$ according to the pointed type of $S$. Then $\mathbb E[a\mid X_S]=q$ by stationarity. For $A=\sum wa$ and $B=\sum w$, this gives $\mathbb E(A-qB)=0$. The verifier indexes all 90 pointed types, including those absent on tetrahedron-free rows.

Now expose four root positions. Given the root samples, let $f(i)$ indicate selection of vertex $i$ by a rule depending only on the roots and that one vertex. For $m=\sum_i x_i f(i)>0$, set $y_i=x_i f(i)/m$. The conditional expectation on three fresh samples is

$$
\mathbb E[(q-E(X,Y,Z))f(X)f(Y)f(Z)\mid\text{roots}]
=m^3(q-F(y))\ge0.
$$

If $m=0$ the left side is zero. For [rule](filters.py) $j$, let $L_j$ count the four-subsets whose three remaining samples all pass, and let $P_j$ count those also forming an edge. Consequently $\mathbb E(qL_j-P_j)\ge0$. The acceptance criteria are invariant under relabeling, as checked in `filters.prepare`.

## 3. The integer test

Let $K=10^{12}$, $h=105K$ and use the nonnegative integers $b_j$ from the certificate. Set

$$
A'=A-3\sum_j b_jP_j,\qquad B'=B-3\sum_j b_jL_j.
$$

There are 35 choices of four roots, so 105/35 gives the factor three. Both signs are negative. We have $\mathbb E(A'-qB')\ge0$. Since $\max|w|+\sum_j b_j<K$, every $h+B'$ is positive.

The verifier computes the maximum over the enumerated rows of

$$
\frac{hN_g+D A'}{D(h+B')}.
$$

Call this maximum $U$. Taking expectations after clearing denominators yields

$$
q(h+\mathbb E B')\le h\mathbb E C_g+\mathbb E A'\le U(h+\mathbb E B').
$$

This proves $q\le U$. The two [integer](checks/filters.log) [scans](checks/comparison.log) use different backgrounds. The second sets $b_j=0$ throughout. All comparisons of corrected fractions use Python integers.

The catalog uses one representative for each six-position isomorphism type. Every allowed seven-position system can be relabeled so that its first six positions match a representative. Trying all allowed extensions therefore suffices because the row value is invariant under permutations. The program checks the six-position coverage independently and relies on the upstream extension enumeration.

## 4. The obstruction

Fix the raw coefficients $C_g$ of [candidate.json](candidate.json). At $t=557787487/10^9$, let $a_{gj}$ and $b_{gj}$ count pointed occurrences of type $j$ with and without requiring the extra edge, respectively. A row maximum at most $t$ using only real pointed coefficients $z_j$ and positive denominators would imply, on every row,

$$
105(C_g-t)+\sum_j z_j(a_{gj}-t b_{gj})\le0.
$$

The [multiplicities](barrier.json) on 64 rows satisfy

$$
\sum_g m_g(a_{gj}-t b_{gj})=0\quad\text{for all }j,
\qquad \sum_g m_g(C_g-t)>0.
$$

Their positive weighted sum contradicts the required inequalities. [barrier.py](barrier.py) decodes the masks and checks the identities from the scan. The three-filter certificate achieves $374544508617197/671483232694272<t$ on this same background. This proves the stated strict separation with fixed coefficients.

## Scope

The source files and logs in this repository support a computer-assisted proof subject to the mathematical reduction and the correctness of the external enumeration and arithmetic. See the [verification boundary](README.md#what-is-checked) for the precise role of Lean.
