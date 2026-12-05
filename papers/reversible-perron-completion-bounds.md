# Perron roots of reversible Markov completions

Yale Thomas

> **Author and AI disclosure.** Yale Thomas is an amateur, not a trained mathematician. This
> work was developed with heavy AI assistance from the Gemini, Claude and Codex model families,
> covering conjecture development, proofs, Lean 4 formalization, computational verification,
> review and writing. It has not been peer-reviewed by human mathematicians. Read every
> paper-only proof and every citation with that in mind. The author takes responsibility
> for the results, citations and text.

## Abstract

We ask what a marked principal block determines about $\rho(DK)$ for a reversible
transition matrix $K$ and a positive diagonal $D$. Given the stationary masses, mutual
flows and weights above one at $k\ge1$ marked states, with unit weights elsewhere, the Perron
roots $\rho(DK)$ over all completions form $[L,U]$.
The lower endpoint comes from lumping the hidden states. A sum-of-squares bound gives the
upper endpoint, attained by giving each mark a private returning neighbor and putting
any leftover mass in a holding state. Every intermediate value occurs on at most
$2k+1$ states. For positive hidden mass and a connected quotient, irreducible completions
attain every value in $[L,U)$ and reach $U$ exactly when the leftover mass vanishes and every
component of the upper construction has the same Perron root. The hidden graph may vary.

## 1. Introduction

Let $K$ be a finite reversible transition matrix with positive stationary law $\pi$.
Fix the masses $\pi_i$, flows $\pi_i K_{ij}$ and multipliers $s_i>1$ at $k\ge1$ marked
states. The diagonal matrix $D$ carries these multipliers at the marks and one elsewhere.
The unknowns are the number of hidden states, their masses and all flows involving them.
Theorems 2 and 3 give the exact range of $\rho(DK)$. The lower endpoint $L$ is the Perron
root after lumping the hidden states into one cell. The upper endpoint $U$ comes from
an explicit quadratic bound on the marked coordinates. One private returning neighbor
per mark and a separate holding state attain it. A continuous family on at most $2k+1$
states fills the interval $[L,U]$.

With a connected quotient, Theorem 4 gives the irreducible range. Positive flow $e$
inside the hidden set excludes $U$ from that range, leaving $[L,U)$. At $e=0$, $U$ is
attained irreducibly exactly when all components of the private-neighbor construction
have root $U$. In that case a merger of private neighbors connects the components
without changing the root.

The hidden graph is unrestricted. On a fixed graph, $[L,U]$ remains an outer bound,
and the sharp endpoints on that graph are open in general. Reversible mutation-selection
matrices provide one instance of this weighted block problem (Altenberg 2015, Theorems
10 and 13). A Hamming cube with single-site mutations, for example, prescribes edges
that the endpoint constructions are free to choose.

Engel, Schneider and Sergeev (2014) characterize the Perron roots of nonnegative matrices
with fixed dimensions, a prescribed graph and prescribed row sums. Here the flow rows
sum to stationary masses, the marked block is fixed, and the hidden dimension can vary.

The lower bound is a Rayleigh compression. In the upper bound, the mass of a hidden
state is the sum of its flows and its weight is one. Completing the squares bounds each
mark-to-hidden edge using the hidden state's term in the denominator. This eliminates the
unobserved vectors and leaves a $k$ by $k$ matrix test, even if the completion has many
more states. Section 5 studies equality at the lower endpoint. Section 6 treats partial
block measurements, and Section 7 relates the one-mark compression to an existing
Rayleigh bound.

## 2. Data and weighted Rayleigh quotients

Write $P=(P_1,\ldots,P_k)$ for the $k\ge1$ marked states and $C$ for their complement.
A matrix called a flow has entries $A_{xy}=\pi_x K_{xy}$. It is symmetric and entrywise
nonnegative, and its row sums are $\pi$. Conversely, a symmetric nonnegative matrix
with positive row sums of total one determines a reversible kernel by row division.
Use $w_{P_i}=s_i$ and $w_y=1$ for $y\in C$. With $\Pi=\operatorname{diag}(\pi)$, the
matrix $S=\Pi^{1/2}K\Pi^{-1/2}$ is symmetric. Both $KD$ and $DK$ are similar to
$D^{1/2}SD^{1/2}$. The latter is symmetric and entrywise nonnegative, so its largest
eigenvalue is its spectral radius. In particular, on writing $g=\Pi^{1/2}D^{-1/2}f$,
the Rayleigh principle gives
$$
\gamma(A)=\rho(DK)=
\max_{f\ne0}\frac{\sum_{x,y} A_{xy}f_x f_y}{\sum_x\pi_x f_x^2/w_x}.
$$
Replacing $g$ by $|g|$ also proves the spectral-radius claim directly. A maximizing
vector solves $Kf=\gamma(A)D^{-1}f$. A positive solution of that equation certifies
the Perron root, whether or not the kernel is irreducible. A formal row of zero mass
in a flow is deleted before taking the quotient.

The measured data are
$$
\alpha_i=\pi_{P_i},\qquad F_{ij}=A_{P_i P_j},\qquad
c=1-\sum_i\alpha_i,\qquad u_i=\alpha_i-\sum_j F_{ij},\qquad
e=c-\sum_i u_i.
$$
Here $c$ is the hidden mass, $u_i$ the flow from mark $i$ to the hidden set, and $e$
the total within that set, counted as a sum over ordered pairs. Call the data
*feasible* when $\alpha_i>0$, $F$ is symmetric and entrywise nonnegative,
$u_i\ge0$ and $e\ge0$. The inequalities imply $c\ge0$ and are necessary for a
completion. The quotient flow
$$
Q=\begin{pmatrix} F&u\\ u^\top&e\end{pmatrix}
$$
is itself a completion. The cell $C$ has mass $c$ and weight one and is omitted
when $c=0$. Let $H$ denote the flow that keeps $F$, attaches a private state of mass
$u_i$ to $P_i$ with flow $u_i$ in each direction, and uses a holding state of mass
$e$. A private state and the holding state have weight one. Zero masses are omitted.
Define $L=\gamma(Q)$ and $U=\gamma(H)$. Figure 1 of the PDF draws both constructions.

**Lemma 1.** Every completion satisfies $\gamma(A)\ge L$.

*Proof.* Use a vector equal to $x_i$ at $P_i$ and a common $z$ at the hidden states.
The numerator and denominator are
$$
x^\top Fx+2z u^\top x+ez^2,\qquad
\sum_i\alpha_i x_i^2/s_i+cz^2.
$$
These are the quotient forms. Taking their maximum gives $L$. This is the weighted
compression underlying quotient interlacing (Haemers 1995, Theorem 2.1 and Corollary 2.3).
If $c=0$, the hidden terms vanish, and the marked matrix determines the root. $\square$

## 3. The exact completion interval

**Theorem 2.** For $t\ge1$ define
$$
B_t(x)=x^\top Fx+\frac{1}{t}\sum_i u_i x_i^2
                  -t\sum_i \frac{\alpha_i}{s_i} x_i^2.
$$
If $B_t(x)\le0$ for every $x$, all completions have $\gamma(A)\le t$.
Conversely, if $\gamma(H)\le t$ then $B_t\le0$. In particular $B_U\le0$ and
$\gamma(A)\le U$ for all completions.

*Proof.* Put $x_i=f_{P_i}$. Subtract the shifted Rayleigh form
$$
\sum_{x,y} A_{xy}f_xf_y-t\sum_x\pi_x f_x^2/w_x
$$
from $B_t(x)$. The difference is
$$
\begin{aligned}
R_t(f)={}&
\frac1t\sum_i\sum_{y\in C} A_{P_i y}(f_{P_i}-tf_y)^2\\
&+\frac12\sum_{y,z\in C} A_{yz}(f_y-f_z)^2\\
&+(t-1)\sum_{y,z\in C}A_{yz}f_y^2 .
\end{aligned}
$$
The first line follows by using $\sum_{y\in C}A_{P_i y}=u_i$. In the second,
symmetry gives $\frac12\sum A_{yz}(f_y-f_z)^2=\sum A_{yz}(f_y^2-f_y f_z)$.
Together they use exactly the hidden row masses in the denominator.
All three terms are nonnegative. For $H$, set the private value at mark $i$
to $x_i/t$ and the holding value to zero. Then $R_t(f)=0$, so $\gamma(H)\le t$
implies $B_t(x)\le0$. The all-ones vector gives a quotient greater than one
because $\sum_i \alpha_i/s_i+c<1$. In particular $U>1$, so one can put $t=U$.
$\square$

For a given completion, equality at $U$ is equivalent to the existence of a
nonzero vector with $B_U(x)=0$ and $R_U(f)=0$. The latter requires matching each
mark-to-hidden edge to $f_{P_i}=Uf_y$. It also requires $f_y=0$ whenever the
hidden part of row $y$ has positive mass. These conditions follow term by term
from the displayed identity. Section 4
uses them with a strictly positive Perron vector.

**Theorem 3.** For feasible data, the attainable roots over
all finite reversible completions form $[L,U]$. Every point in this interval
is attained on at most $2k+1$ states.

*Proof.* Use the marked states and hidden masses of $H$. For $c>0$, lift $Q$ to
a flow $\widehat Q$ on these states. Keep $F$, put flow $u_i o_y/c$ between
mark $i$ and a hidden state of mass $o_y$, and put $e o_y o_z/c^2$ between
hidden states $y$ and $z$. Since $\sum_y o_y=c$, the marked row sums are
$\alpha_i$ and each hidden row sums to $o_y(\sum_i u_i+e)/c=o_y$. The lift
thus has the masses and weights of $H$.

For any vector $f$, the lift's numerator equals the quotient numerator at
$(x,\bar z)$, where $\bar z=c^{-1}\sum_y o_y f_y$. Its denominator is at least
the quotient denominator by $\sum_y o_y f_y^2\ge c\bar z^2$. When $(x,\bar z)$
vanishes, the numerator is zero. Otherwise the quotient numerator is at most
$L$ times its denominator. The lift has root at most $L$, and Lemma 1 gives equality.
At $c=0$, set $\widehat Q=Q=H=F$ on the marks.

For $0\le\lambda\le1$ consider
$$
A_\lambda=(1-\lambda)\widehat Q+\lambda H.
$$
All these flows have the measured block and fixed row masses. The maximum
Rayleigh quotient is continuous in $\lambda$, since the symmetric matrix
$D^{1/2}\Pi^{-1/2}A_\lambda\Pi^{-1/2}D^{1/2}$ is affine in $\lambda$ on the
common positive-mass support. Its endpoint values are $L$ and $U$, so every
intermediate value occurs. The previous bounds exclude all other values
regardless of the number of hidden states. $\square$

The floor uses at most $k+1$ states. The ceiling and the interpolating family use
at most $k$ private neighbors and one holding state, in addition to the marks.
The upper test can also be used without forming $H$. Its matrix
$F+\operatorname{diag}(u)/t-t\operatorname{diag}(\alpha_i/s_i)$ is strictly
decreasing in the positive semidefinite order for $t>0$. Theorem 2 identifies
$U$ as the least $t\ge1$ for which that matrix is negative semidefinite.

## 4. Irreducible completions

A flow is connected when its positive off-diagonal entries join all its states.
This is equivalent to irreducibility after row division. If $c>0$, any connected
completion projects to a connected quotient on the marks and the hidden cell.
Conversely, a connected quotient implies that some $u_i>0$ and that every
component of the marked block has at least one such mark. The conditional-mass
lift then joins every hidden state of positive mass to each of those marks, so it
is connected. If $c=0$, the data determine the whole flow and this criterion simply
tests connectivity of $F$.

**Theorem 4.** Suppose $c>0$ and the quotient is connected.
Every rate in $[L,U)$ has an irreducible completion on at most $2k+1$ states,
and the irreducible supremum is $U$. An irreducible completion attains $U$ if
and only if $e=0$ and every component of $H$ has root $U$. In that case the
attaining completion also uses at most $2k+1$ states.

*Proof.* The lift is connected, and its positive edges remain in $A_\lambda$
for $0\le\lambda<1$. The rates of these flows tend to $U$ and start at $L$.
If $L<U$, continuity gives every rate in $[L,U)$. If the endpoints coincide,
the lift already attains their common value.

Suppose a connected completion attains $U$. A positive maximizing vector $f$
exists by Perron–Frobenius. Theorem 2 forces $R_U(f)=0$. If $e>0$, the last term
of $R_U(f)$ is strictly positive, since $U>1$ and the sum of the hidden flows is
$e$. Thus $e=0$. In particular $e>0$ forces $L<U$, since the connected lift attains $L$.
The marked vector $x$ is positive and satisfies $B_U(x)=0$.
Extending it to $H$ by $x_i/U$ on each private state gives a positive maximizing
vector for $H$. Its restriction to every component solves the eigen-equation
there, so the component roots all equal $U$.

For the converse, let $e=0$ and suppose all component roots equal $U$.
Each component contains a private state of positive mass because the quotient
is connected. Choose one such state per component. Take a positive Perron
vector on each component in the flow eigen-equation
$$
\sum_y H_{xy} f_y=U\,\pi_x f_x/w_x .
$$
Scale each vector so its value on the chosen state is one. Identify the chosen
states, adding their masses and flows. At every other row the equation is
unchanged. At the merged row it holds by adding the equations of the old rows,
since all chosen states have weight one and the same vector value. The new
flow keeps $F$ and the marked masses, is connected, and has root $U$ by the
positive eigenvector. It uses no more states than $H$. $\square$

For example, take two marks of mass $1/3$, both of weight $2$, with $F$ diagonal
and both diagonal entries $1/6$. Then $c=1/3$, the two private masses are $1/6$,
and $e=0$. The two components of $H$ are identical. Their root $(1+\sqrt5)/2$
is attained by the connected three-state flow
$$
\frac16\begin{pmatrix}1&1&0\\1&0&1\\0&1&1\end{pmatrix}
$$
with the marks at the two ends. In contrast, the six-cycle data of Section 8
have positive $e$, and their irreducible interval is half-open.

## 5. Equality at the floor

**Theorem 5.** Suppose $c>0$. Write $K_Q$ for the quotient
kernel and let $y>0$ solve $K_Qy=LD_Q^{-1}y$, where $D_Q$ assigns the marked
weights and weight one to $C$. In particular such a $y$ exists when the
quotient is connected. A completion has $\gamma(A)=L$ if and only if each
hidden state $j$ satisfies
$$
\sum_i (y_{P_i}-y_C)\left(K_{jP_i}-\frac{u_i}{c}\right)=0 .
$$

*Proof.* Lift $y$ to $f$ by using $y_C$ at every hidden state. The marked rows
of $Kf=LD^{-1}f$ hold from the data, since the total hidden flow from mark
$i$ is $u_i$. A hidden row of $Kf$ is $y_C+\sum_i K_{jP_i}(y_{P_i}-y_C)$.
The corresponding quotient row uses $u_i/c$ in place of $K_{jP_i}$. The
displayed identity therefore says exactly that the lifted vector solves the
eigen-equation. When it holds, positivity certifies the top eigenvalue.
Conversely, if the completion attains $L$, Lemma 1 makes $f$ a maximizer.
The Rayleigh eigen-equation holds at every row and gives the identity.
$\square$

Lumpability for this partition requires each $K_{jP_i}$ to be constant over hidden $j$
(Kemeny and Snell 1960, Section 6.3). The equality identity constrains a weighted sum,
so an individual entrance rate can vary across hidden states. If the quotient
has no positive vector at $L$, entrance rates alone cannot decide equality,
as the following example shows.

**Proposition 6.** Take four states $(a,1,2,b)$ of
mass $1/4$ each with marked weights $w_a=2$ and $w_b=29/20$. State $b$ is
isolated. The remaining transition block is
$$
K_\tau=\begin{pmatrix}
1/2&1/2&0\\
1/2&1/2-\tau&\tau\\
0&\tau&1-\tau
\end{pmatrix},
\qquad 0\le\tau\le1/2 .
$$
At $\tau=0$ and $\tau=1/2$ the block measurements and all entrance rates
to the marks agree. The corresponding roots are $3/2$ and $L=29/20$.

*Proof.* Both kernels are symmetric. The quotient has one isolated marked
state $b$ and a component $(a,C)$ with root $(7+\sqrt{17})/8<29/20$.
The entrance rates into $a$ from states $1,2$ are $1/2,0$ and those into $b$
are both zero. At $\tau=0$, the weighted block on $(a,1)$ has root $3/2$.
At $\tau=1/2$ the weighted block on $(a,1,2)$ has characteristic polynomial
$t^3-3t^2/2-t/4+1/2$. At $29/20$ its value is positive, and its derivative
is positive and increasing for $t\ge29/20$, so its root is below $29/20$.
$\square$

There is a test for arbitrary quotient connectivity. In the shifted form
$L\Pi D^{-1}-A$, the hidden block $\Pi_C(L I-K_{CC})$ is positive definite.
In fact the hidden Rayleigh quotient is at most one, by $2f_y f_z\le f_y^2+f_z^2$
and the hidden row sums $\,\sum_{z\in C}A_{yz}\le\pi_y$. Since $L>1$, the
Schur complement criterion (Horn and Johnson 2013) gives the equivalence
$$
\gamma(A)=L
\quad\Longleftrightarrow\quad
\operatorname{diag}(\alpha)
\left[LD_P^{-1}-K_{PP}-K_{PC}(L I-K_{CC})^{-1}K_{CP}\right]\succeq0 .
$$
For $c=0$, only the marked block appears and $L$ is automatic. The test
requires the hidden within-block dynamics when $c>0$, as Proposition 6
illustrates.

## 6. Partial block measurements

**Theorem 7.** Fix the marked masses and weights. Let $\Phi$
be a nonempty polytope of feasible $F$ specified by finitely many additional
linear equations and weak inequalities. The range over all completions with
$F\in\Phi$ is
$$
\left[\min_{F\in\Phi} L(F),\ \max_{F\in\Phi} U(F)\right].
$$
Every rate in this interval is attained on at most $2k+1$ states. The left
endpoint is the value of a semidefinite program. Some vertex of $\Phi$ attains
the right endpoint.

*Proof.* Feasibility gives $0\le F_{ij}\le\alpha_i$, so $\Phi$ is compact.
The quotient normalized by its fixed masses and weights has symmetric matrix
$M_Q(F)$ affine in $F$. For $c>0$ its entries on the marked block are
$F_{ij}\sqrt{s_i s_j/(\alpha_i\alpha_j)}$, with couplings
$u_i\sqrt{s_i/(\alpha_i c)}$ into $C$ and diagonal entry $e/c$ there. If
$c=0$, the matrix on the marks suffices. Thus $L(F)$ is continuous. For
$H$ each private coupling in the symmetric matrix is $\sqrt{s_i u_i/\alpha_i}$.
A vanishing private mass can be represented by a zero row and column.
Keeping a holding eigenvalue one even at zero holding mass leaves the top
eigenvalue unchanged because $U>1$. These matrices give continuous $U(F)$.

The image of $\Phi\times[0,1]$ under $(F,\lambda)\mapsto (1-\lambda)L(F)+\lambda U(F)$
is compact and connected. It has the stated endpoints and is exactly the range
by Theorem 3. To compute its left endpoint, minimize a scalar $t$ with
$F\in\Phi$ and $tI-M_Q(F)\succeq0$. For each $t\ge1$, the constraint $U(F)\le t$
is equivalent by Theorem 2 to $B_t\le0$, a linear matrix inequality in $F$.
Take $t$ to be the maximum of $U$ over the vertices. Convexity of the sublevel
set gives $U(F)\le t$ throughout the polytope. $\square$

**A twelve-vertex example.** Take four marks, each of mass $1/10$ and weight $2$.
The measured off-diagonal marked flows are zero. For the diagonals $d_i$ the
partial data require $d_1+d_2\ge1/10$. Feasibility leaves $0\le d_i\le1/10$,
since $c=3/5$ and $\sum_i u_i\le2/5$. The triangle for $(d_1,d_2)$ and the
square for $(d_3,d_4)$ give twelve vertex blocks.

Increasing any $d_i$ adds a positive semidefinite rank-one matrix to the
unscaled quotient flow, since it increases the mark and hidden diagonal entries
and decreases their cross-flow by the same amount. Congruence by the fixed mass
and weight factors preserves the order, so $L$ is nondecreasing in each $d_i$.
One can minimize with $d_3=d_4=0$ and $d_1+d_2=1/10$. The Rayleigh maximum is
convex in the diagonals and symmetric under interchanging the first two marks.
Averaging the interchanged points shows that $d_1=d_2=1/20$ minimizes $L$.
At this block the quotient is connected. Its positive eigenvector is invariant
under the two within-pair swaps, so its top root is the root of the weighted
quotient aggregated by those pairs. The characteristic polynomial is
$(6t^3-9t^2-2t+4)/6$, giving $\min L\approx1.397012$.
All weights are at most two, so every completion has root at most two.
At the vertex with all diagonals $1/10$ every mark is isolated and has weighted
root two. The partial interval thus ends at two, while its floor occurs at
the midpoint of an edge of the polytope.

## 7. One marked state

**Corollary 8.** For a mark of mass $\alpha\in(0,1)$, stay probability
$q<1$ and weight $\sigma>1$, put $r=\alpha(1-q)/(1-\alpha)$ and
$\theta=q-r$. Feasibility is $0\le q<1$ and $r\le1$. The Perron root is
at least the larger root $\rho_1$ of
$$
t^2-\bigl(1+\theta+(\sigma-1)q\bigr)t+\sigma\theta=0.
$$
The two-state kernel with rows $(q,1-q)$ and $(r,1-r)$ attains the bound.
Equality for a completion holds exactly when $K_{ja}=r$ for all $j\ne a$.

*Proof.* Compress $D^{1/2}SD^{1/2}$ to the marked coordinate and the unit
vector proportional to $\sqrt\pi$ on the unmarked coordinates. The matrix
is
$$
\begin{pmatrix}
\sigma q & \sqrt{\sigma\alpha/(1-\alpha)}(1-q)\\
\sqrt{\sigma\alpha/(1-\alpha)}(1-q)& 1-r
\end{pmatrix}.
$$
Its trace and determinant give the polynomial. Interlacing gives the lower
bound and the two-state kernel is the quotient attaining it. This quotient
is connected since $q<1$ and $r>0$. Its positive eigenvector in flow
coordinates has $y_a\ne y_C$, since a positive constant vector cannot solve
$K_Qy=\rho_1D_Q^{-1}y$ with distinct weights. Theorem 5 reduces to $K_{ja}=r$.
$\square$

For one mark, Theorem 2 gives $U=(\sigma q+\sqrt{\sigma^2q^2+4\sigma(1-q)})/2$,
the positive root of $t^2-\sigma qt-\sigma(1-q)=0$. It is independent of $\alpha$
for feasible $r\le1$ and equals $\rho_1$ when $r=1$, equivalently $e=0$.

For $d=\sigma-1$, the trial vector $f=w$ in the same compression yields
$$
1+d\alpha+\frac{d^2\alpha(q-\alpha)}{1+d\alpha}.
$$
The quotient at this vector has numerator $1+2d\alpha+d^2\alpha q$ and
denominator $1+d\alpha$. The displayed expression is Altenberg's covariance
bound (2015, Theorem 13) for the one-mark weights. Maximizing over the full
two-dimensional subspace tightens the trial-vector bound. The two-state
completion proves optimality from $(\alpha,q,\sigma)$ alone.

A directed cycle violates the lower bound. Let $K$ on three states stay or
move forward cyclically with probability $1/2$ each. Its stationary law is
uniform. At mark $0$ and $\sigma=2$, the Perron root is the largest root of
$t^3-2t^2+5t/4-1/2$, about $1.347810$, below $\rho_1=(7+\sqrt{17})/8$ and
Altenberg's expression $11/8$ at the same data. The determinant gives the
cubic, and its largest root is between $67/50$ and $27/20$.

More detailed return data constrain the root through a scalar resolvent.
The spectral-law representation is standard for symmetrizable kernels. Let
$\mu_a$ be the spectral law of $S$ at $a$. Its moments are $(K^m)_{aa}$, also determined
by the first-return distribution by conditioning on the first return. If an eigenvalue
$t>1$ of $KD$ has an eigenvector with nonzero marked coordinate, the rank-one perturbation
of $S$ gives
$$
(\sigma-1)\int\frac{x}{t-x}\,d\mu_a(x)=1 .
$$
Apply $(tI-S)^{-1}$ to the eigen-equation of $SD$ and read its marked coordinate.
At the Perron root such a vector exists, since every component disjoint
from the mark has root one. For a law $\nu$ on $(-\infty,1]$ of mean $q$ with
positive mass at $1$, the equivalent root equation is $G_\nu(t)=0$, with
$$
G_\nu(t)=(\sigma-1)\left(q+\int\frac{x^2}{t-x}\,d\nu(x)\right)-t.
$$
The function decreases strictly on $t>1$, from $+\infty$ to $-\infty$.
The measure $\mu_a$ has mass at least $\alpha$ at $1$, because
$\sqrt\pi$ is a unit eigenvector there. Thus the Perron root is the only
eigenvalue above one with a nonzero marked coordinate.

If only a containing interval $[x_-,x_+]$ for the support off a simple
eigenvalue $1$ is known, together with the first moment $q$, the mass off $1$
has conditional mean $\theta=(q-\alpha)/(1-\alpha)$. For $x_-<x_+<1$,
replace that mass by the endpoint law
$$
\nu=\alpha\delta_1+(1-\alpha)\bigl(p\delta_{x_-}+(1-p)\delta_{x_+}\bigr),
\qquad p=\frac{x_+-\theta}{x_+-x_-}.
$$
The chord of the convex function $x/(t-x)$ dominates that function on
$[x_-,x_+]$, so at the Perron root $G_\nu(t)\ge0$. Its zero gives an upper
bound. This is the two-node Markov–Krein moment bound (Krein and Nudelman
1977). It uses the support and mean information in the return law.

## 8. Two marked states

An unequal-weight example has $\alpha_a=\alpha_b=1/6$ and measured flow
$$
F=\frac1{24}\begin{pmatrix}2&1\\1&1\end{pmatrix},
\qquad (s_a,s_b)=(3,2).
$$
Thus $(u_a,u_b,e)=(1/24,1/12,13/24)$. The endpoint roots are the largest
roots of $64t^3-180t^2+117t-12$ and $8t^4-16t^3-11t^2+15t+6$,
respectively. They are about $1.904130$ and $2.160335$. The holding
eigenvalue one is omitted from the upper polynomial.

For either marked state, the two-mark floor strictly exceeds its one-mark
floor when its stay probability is below one. To see this at $a$, take the
positive two-state quotient vector $(x,z)$ for the one-mark floor. Use $x$
at $a$ and $z$ at every other state in the two-mark quotient. That trial
keeps the numerator of the one-mark quotient by compression. Weighting $b$
reduces the denominator by $\alpha_b z^2(1-1/s_b)>0$. The numerator was
positive, so the larger quotient gives the strict inequality. This argument
includes $c=0$.

**Six-cycle example.** The lazy six-cycle stays with probability $1/2$ and moves
to each neighbor with probability $1/4$. Two nonadjacent marks have masses
$1/6$, marked diagonal flows $1/12$ and cross-flow zero. Give each mark weight
$2$. Then $u_a=u_b=1/12$ and $e=1/2$. The equal marked coordinates in the quotient
reduce its top eigenvalue calculation to the two-state problem of Corollary 8.
The two private components give the upper endpoint. The interval is
$$
\left[\frac{7+\sqrt{17}}8,\ \frac{1+\sqrt5}2\right]
\ \approx\ [1.390388,1.618034].
$$
With opposite marks $0,3$ the quotient vector has equal marked values and every
hidden state enters the marks at total rate $1/4$. This is $(u_a+u_b)/c$,
so Theorem 5 gives equality at $L$. The entrance rates into mark $0$ from
states $1$ and $2$ are $1/4$ and $0$, respectively. Thus equality allows
nonconstant individual entrance rates.

With marks $0,2$ the root is about $1.427319$, the largest root of
$16t^3-40t^2+28t-5$. Reflection of the cycle interchanges $0,2$ and $3,5$,
fixing $1,4$. In the positive Perron vector, the coordinates are constant
on the reflected pairs. The characteristic polynomial on those four cells
is $t(16t^3-40t^2+28t-5)/16$. The marked flow block is unchanged,
while $(K^2)_{02}=1/16$ compared with $(K^2)_{03}=0$. Figure 2 locates the two
rates in the interval. The ceiling is available to reducible completions,
and irreducible completions approach it from below by Theorem 4.

For the directed six-cycle with the same stay probability and marks $0,2$,
the data and weights are unchanged and reversibility fails. The weighted
eigen-equations multiply around the cycle to give
$(t-1)^2(2t-1)^4=1$. The positive Perron root satisfies
$(t-1)(2t-1)^2=1$, and is about $1.347810$, below $L$.

## 9. Prescribed graphs and outside masses

The quotient test uses neither a graph nor individual hidden masses. The
upper endpoint construction assigns masses $u_i$ and $e$ by design. Fixing
the outside masses in advance can prevent that assignment even on an unrestricted
graph. On a prescribed graph, the equality equations of Theorem 2 impose a
constraint on every positive marked-to-hidden edge. Determining sharp attainable
roots with fixed support remains open. For partial data,
Theorem 7 reduces the upper endpoint to a finite vertex problem. The number of
vertices can be large, and the reduction does not give an efficient general
algorithm for maximizing $U$.

## Formal verification and code availability

Lean 4 checks the Rayleigh interval and its cardinality bound through
`kPeak_local_range` and `twoPeak_local_range` in `Minimal.Selection.TwoPeakBounds`.
The same module checks the strict one-mark comparison (`twoPeak_floor_gt_onePoint`),
the two-mark entrance identity (`twoPeak_floor_eq_iff`), the antipodal floor and
the directed six-cycle (`antipodalSix_attains_floor` and
`directedSix_breaks_twoPeak_floor`). `Minimal.Selection.PeakBounds` checks the
one-mark resolvent bounds, lower equality, and finite witnesses through
`peak_resolvent_sandwich`, `peak_lower_bound_eq_iff`, `two_state_attains` and
`directed_cycle_breaks_lower_bound`. The resolvent and lower equality statements in Lean
use a marked eigenvector hypothesis.

The variational identification with the Perron root, the irreducible range (Theorem 4),
the entrance identity for general $k$, the disconnected example, the Schur-complement
floor test and partial-data optimization are proved here on paper. The verified cycle
results in `Minimal.Selection.TwoPeakReturns` supplement the six-cycle example. The
repository's `README.md` describes the declarations, and `scripts/check.sh` audits their axioms.

The verifier `papers/check.py` checks the examples with
exact rational polynomial arithmetic and 60-digit square roots.

## References

- L. Altenberg, *Fundamental properties of the evolution of mutational robustness*,
  arXiv:1508.07866 (2015). <https://arxiv.org/abs/1508.07866>
- G. M. Engel, H. Schneider and S. Sergeev, *On sets of eigenvalues of matrices with prescribed
  row sums and prescribed graph*, Linear Algebra Appl. 455, 187–209 (2014).
  <https://doi.org/10.1016/j.laa.2014.05.010>
- W. H. Haemers, *Interlacing eigenvalues and graphs*, Linear Algebra Appl. 226–228, 593–616
  (1995). <https://doi.org/10.1016/0024-3795(95)00199-2>
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013).
  <https://doi.org/10.1017/CBO9781139020411>
- J. G. Kemeny and J. L. Snell, *Finite Markov Chains*, Van Nostrand (1960), Section 6.3.
  Springer reprint (1976). <https://link.springer.com/book/9780387901923>
- M. G. Krein and A. A. Nudelman, *The Markov Moment Problem and Extremal Problems*,
  Transl. Math. Monogr. 50, American Mathematical Society (1977).
  <https://doi.org/10.1090/mmono/050>
