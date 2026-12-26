# A finite approach to the two-radius incidence bound

This note records the finite proof that led to the formalization of Lemma 3. The Lean proof has since simplified several steps. Section 4 maps the changes, including the replacement of the auxiliary grid path in Section 2.3. The full arbitrary-constant conclusion is proved for both fields in SharpIncidence.lean. The frozen manuscript is unchanged.

The branching quantities and the scale-selection method build on Cohen, Pohoata and Zakharov. The proof here uses a finite lattice argument for changing the incidence radius and finite estimates for selecting scales.

Let $K=\mathbb R$ or $\mathbb C$, $h=1$ or $2$ respectively. Identify $K$ with $\mathbb R^h$ for boxes, and use the ordinary absolute value on $K$ for balls. In both cases $|uv|=|u||v|$. Constants in comparisons may depend on the fixed bounds and on the desired exponent loss.

Fix $0<r\le1$, $J\ge1$ and $c_0,C_0>0$. Consider a finite list of indexed triples $(a_i,b_i,c_i)$ in a bounded set, with test intercepts $d_i=b_i-c_i a_i+e_i$. Assume
$$
 |e_i|\le C_0 r,\qquad |b_i-c_j a_i-d_j|\ge c_0 r
 \quad\text{for every }i,j.
$$
For each $0<u,w\le1$ with $uw=r$, every box
$$
 R(u,w,v)=\{ |a-a_*|\le u,\ |c-c_*|\le w,\ 
 |b-b_*-c_*(a-a_*)|\le v\},\qquad v=r
$$
contains at most $J$ flags. Then for every $\zeta>0$ the number of flags is at most $C_\zeta J r^{-3h/2-\zeta}$. Multiplicity is allowed throughout. In the Lean definition Incidence, allowing $0<J<1$ only adds the empty family, since every flag lies in its own box of widths $1,r,r$.

## 1. A finite estimate for changing the incidence radius

Work first with probability distributions $\mu$ on finitely many rational points $p=(a,b)$ and $\nu$ on finitely many rational lines $l=(c,d)$. Rational in the complex case means Gaussian rational. Assume all coordinates have modulus at most $A$, with $A\ge 1$. Let $m_\mu(s)$ denote the maximum mass of a ball of radius $s$ in the point parameter space, and define $m_\nu$ in the same way. A ball of radius $D s$ has mass at most $C(1+D)^{2h}m_\mu(s)$ by a box covering. The same bound holds for lines.

Fix a finite list of consecutive dyadic scales $s,s/2,\ldots$ with largest scale at most one. Choose the lattice $\Lambda=M^{-1}\mathbb Z^h$ with $M$ a common multiple of finitely many denominators specified below. All scales and point and line coordinates belong to this lattice in the appropriate dimension. Make $M$ sufficiently large that $Ms'\ge 10(A+1)$ for the smallest scale $s'$. Write $\int_\Lambda$ for the normalized sum $M^{-2h}\sum_{(c,d)\in\Lambda^2}$ in line space. All sums inside these integrals have finite support.

Let $L$ be a fixed large positive integer, for instance $100(A+1)$ rounded up, enlarged if the starting incidence cutoff requires it. Define
$$
 \phi_s(z)=s^{-h}\mathbf 1_{[-Ls,Ls)^h}(z),\qquad
 z_p(c,d)=b-ca-d.
$$
Let $\nu_s$ be the density relative to the normalized lattice sum obtained by translating each line of $\nu$ uniformly by a lattice point of $[-s,s)^{2h}$. Define
$$
 B(s)=\int_\Lambda\nu_s(c,d)\sum_p\mu(p)\phi_s(z_p(c,d)).
$$
This is an average over independent points, lines and small translations. Every pair with original residual at most $50s$ contributes its full normalized weight $s^{-h}\mu(p)\nu(l)$ when $L>50+\sqrt2(A+1)$. For a general fixed starting cutoff use the same inequality with that cutoff in place of 50. Every pair with residual greater than $\sqrt2(L+A+1)s$ contributes zero. These two properties suffice for the application.

We claim
$$
 |B(s)-B(s/2)|\ \lesssim\ s^{-3h/2}\sqrt{(1+\log(1/s))m_\mu(s)m_\nu(s)}. \tag{1}
$$

### 1.1. An exact difference of box averages

Write $\alpha=s/2$. Partition a half-open cube of radius $s$ into translates of the cube of radius $\alpha$, one for each choice of coordinate signs. Do this for both the line translation and the residual cutoff. The power $s^{-h}$ changes by the number of residual subcubes. Thus
$$
 B(s)-B(\alpha)=\int_\Lambda \nu_\alpha(c,d) F(c,d),\qquad
 F=\sum_p \mu(p)\psi_a(z_p(c,d)),
$$
where
$$
 \psi_a(z)=\mathbb E_u[\phi_\alpha(z-u)-\phi_\alpha(z)],
 \qquad u=\alpha(ea+f+Lg).
$$
Here $e,f,g$ are independent uniform sign vectors in $\{-1,1\}^h$, viewed as elements of $K$. In particular $\mathbb E u=0$ and $|u|\le C\alpha$. The box partition identity holds for every real residual, even on the boundary. No divisibility assumption on the residual is needed.

The translated line density has mass one and is at most $C\alpha^{-2h}m_\nu(s)$ since the translating cube contains exactly $(2M\alpha)^{2h}$ lattice points. Put
$$
 \eta(c)=(D-|c|^2)_+^2,\qquad D=(A+3)^2+1,\qquad x_+=\max(x,0).
$$
It is at least one on the slope support of $\nu_\alpha$. Cauchy–Schwarz reduces (1) to
$$
 \int_\Lambda \eta(c)|F(c,d)|^2\lesssim (1+\log(1/s))\alpha^{-h}m_\mu(s). \tag{2}
$$

### 1.2. The two-point sum

Expand the left side of (2) as a weighted sum over ordered pairs $p,p'$. Its kernel is
$$
 K(p,p')=\int_\Lambda \eta(c)\psi_a(z_p(c,d))\psi_{a'}(z_{p'}(c,d)).
$$
Set $t=|a-a'|$. A nonzero summand requires $|b-b'|\le C(t+\alpha)$, because $c$ is bounded and both residuals are $O(\alpha)$. The trivial bound is $|K|\lesssim\alpha^{-h}$. Indeed $c$ has $O(M^h)$ possibilities and $d$ then has $O((M\alpha)^h)$ possibilities, while the product has size $O(\alpha^{-2h})$. This covers $t\le\alpha$, including repeated points.

For $t>\alpha$, with $u$ as above and $v$ an independent shift for $a'$, solve
$$
 w=(u-v)/(a-a'),\qquad q=u-wa.
$$
Then $z_p(c+w,d+q)=z_p(c,d)-u$ and $z_{p'}(c+w,d+q)=z_{p'}(c,d)-v$. Include the denominators of $w,q$ for every such pair, scale and sign choice, allowing either shift to be zero, in the choice of $M$. This is a finite list of rational coordinates independent of $M$. There is no factor involving the magnitude of $M$ in the conclusion.

Translate the four sums in the expanded product by these lattice vectors. With $w_1=u/(a-a')$ and $w_2=-v/(a-a')$ the result is
$$
 K(p,p')=\int_\Lambda \phi_\alpha(z_p)\phi_\alpha(z_{p'})
 \mathbb E_{u,v}\big[\eta(c-w_1-w_2)-\eta(c-w_1)-\eta(c-w_2)+\eta(c)\big].
$$
The absolute value of the mixed difference is $O((\alpha/t)^2)$ pointwise. Indeed
$$
0\le (x+y)_+^2-x_+^2-2x_+y\le y^2.
$$
Use $x=D-|c|^2$ and $y=2\operatorname{Re}(\bar c w)-|w|^2$. Outside a fixed ball all four terms vanish. Inside, the constant and linear parts cancel exactly in the mixed difference. The error is bounded by a constant times $(|w_1|+|w_2|)^2$ as shown in Cutoff.lean.

The two unshifted cutoffs force $|(b-b')-c(a-a')|\le C\alpha$. Multiplication by $a-a'$ is a similarity of ratio $t$, so $c$ has $O((M\alpha/t)^h)$ choices. For each such $c$, the number of choices of $d$ is $O((M\alpha)^h)$. The choice of $M$ ensures that these estimates absorb additive ones in the lattice counts. The normalized kernel is consequently at most $C t^{-h}(\alpha/t)^2$ in absolute value.

Combining the support restriction and the two bounds gives
$$
 |K(p,p')|\lesssim \alpha^{-h}
 (1+|p-p'|/\alpha)^{-h-2}.
$$
For a fixed $p$, group $p'$ in shells of radii $2^j\alpha$. The mass bound costs $O(2^{2hj}m_\mu(s))$, and the kernel gives $O(2^{-(h+2)j})$. The product is bounded on each shell since $h\le2$, and bounded support gives at most $O(1+\log(1/s))$ shells. This accounts for the logarithm in (2). This proves (2), hence (1). No regularity of the two input distributions has been used.

Only finitely many scales are used for any one configuration. At the final application one may round all point and line coordinates to rationals much more accurately than the terminal residual gap. The error of $b-ca-d$ on bounded boxes is at most a constant times the rounding error. Small balls for rounded data pull back to slightly enlarged balls, and every starting incidence inequality has room for this rounding. The combinatorial partitions below are made on the original flags.

## 2. A finite scale-selection lemma

The input is a function $f$ on
$$
 \mathcal D=\{(x,y,z)\in[0,1]^3:z\le x+y\}.
$$
Write $F(x,y)=f(x,y,x+y)$ on the closed triangle $x,y\ge0$, $x+y\le1$. Fix $3/2<a<A<2$. Suppose $f(0)=0$ and, with a small tolerance $\lambda>0$,
$$
 -\lambda\le f(q)-f(p)\le \|q-p\|_1+\lambda\quad (p\le q),
$$
$$
 f(p\vee q)+f(p\wedge q)\le f(p)+f(q)+\lambda
 \quad (p\wedge q\in\mathcal D),\qquad
 F(x,y)\ge A(x+y)-\lambda. \tag{3}
$$
For $P=(x,y)$ write
$$
 f_P(u,v,w)=f(x+u,y+v,x+y+w)-F(P),\quad
 F_P(u,v)=F(x+u,y+v)-F(P).
$$
Define
$$
 D_P(t)=f_P(0,t,0),\quad
 b_P(t)=f_P(t,t,t)-F_P(t,0)-F_P(0,t)+t,\quad
 E_P(s)=\tfrac12(F_P(s,0)+F_P(0,s)-3s).
$$

**Claim.** There exist positive constants $\lambda_*,\tau,\omega$ depending only on $a,A$ such that for $\lambda\le\lambda_*$ there is a base $P$ with $x+y\le1/8$ and $\tau\le t\le1/8$ satisfying
$$
 b_P(t)+E_P(s)\ge\omega\qquad(t\le s\le1-x-y). \tag{4}
$$
The proof below uses only finite averages. The continuum notation is convenient for functions defined by rounding a finite grid.

### 2.1. Defects and their bounds

Set $\kappa=2a-3\in(0,1)$. Direct substitution in (3) gives
$$
 -\lambda\le D_P(t)\le t+\lambda,\qquad
 D_{P+(u,0)}(t)\le D_P(t)+\lambda,
$$
$$
 D_P(t+u)\ge D_P(t)+D_{P+(0,t)}(u)-\lambda.
$$
For the horizontal comparison apply the second inequality of (3) to the local triples $(0,t,0),(u,0,u)$. For the last inequality use $(0,t+u,0),(0,t,t)$. Write
$$
 \Delta_P(t)=D_P(t)-D_{P+(t,0)}(t).
$$
Then $\Delta_P(t)\ge-\lambda$ and
$$
 b_P(t)=D_{P+(t,0)}(t)-F_P(0,t)+t\ge-\Delta_P(t)-\lambda. \tag{5}
$$

We will use a line segment of approximately good points. Specifically, for a length $0<\ell\le1/16$ and some $m\in[0,1]$ suppose that
$$
 Q_x=(x_0+x,y_0+mx),\qquad 0\le x\le\ell/2,
$$
lies in $x_1+x_2\le1/16$ and that at every $Q_x$
$$
 F_{Q_x}(u,v)\ge a(u+v)-e\ell \tag{6}
$$
for every admissible $u,v\ge0$, with $\lambda\le e\ell$. Interchanging the horizontal and slope coordinates is allowed. The existence of such a segment for any fixed small $e$ is proved in Section 2.3.

For $Q=Q_x$ put $P=Q+(0,mt)$. Then $P+(t,0)=Q_{x+t}$ and
$$
 \Delta_P(t)\le D_{Q_x}((1+m)t)-D_{Q_x}(mt)-D_{Q_{x+t}}(t)+\lambda. \tag{7}
$$
Also for every $s\le1-P_1-P_2$, the two increments entering $E_P(s)$ are each at least $a(s+mt)-e\ell-2mt-\lambda$. Hence
$$
 E_P(s)\ge\kappa s/2-(2-a)mt-e\ell-\lambda. \tag{8}
$$

### 2.2. Finitely many scales and horizontal translates

Choose
$$
 m_*=\kappa/100,\qquad H=10/\kappa,\qquad
 \gamma=\kappa/8,\qquad q=1+\gamma/16.
$$
Take an integer $D\ge1$ with $q^D\ge1+H/m_*$. Choose integers
$$
 K\ge D(\lceil4/\gamma\rceil+1),\qquad
 N\ge 1000(K+1)/\kappa.
$$
Set
$$
 T_*=\ell/(100 H N^3(K+1)),\qquad
 t_0=T_*2^{-N}q^{-K},\qquad
 \tau_0=t_0m_*^N/\ell.
$$
The ratio $\tau_0$ depends only on $a$. Require
$$
 0<e\le\kappa m_*\tau_0/(10^5(K+1)).
$$

If $m\le m_*$, fix $t=t_0$ and average (7) over $x=jt$ for $0\le j<N$. Its right side is bounded above by
$$
 D_{Q_x}(t)-D_{Q_{x+t}}(t)+mt+3\lambda.
$$
The first two terms telescope, so for some $x$ the defect is at most $(t+2\lambda)/N+mt+3\lambda$. Equations (5) and (8) give $b_P(t)\ge-\kappa t/8$ and $E_P(s)\ge\kappa s/4$ for all $s\ge t$ in the required interval.

Suppose $m\ge m_*$. For $0\le i,j<N$, $0\le k\le K$ define
$$
 t_{ijk}=t_0 m^i(1+m)^j q^k.
$$
They all lie in $[\tau_0\ell,T_*]$. Independently for each triple $v=(i,j,k)$ choose an integer $n_v$ uniformly from $0,\ldots,N-1$ and set $x=\sum_v n_v t_v$. Then $x+t_v\le\ell/2$ for every $v$. All increments below lie in the required domains.

Let $g_x(u)=D_{Q_x}(u)/u$, which belongs to $[-1,2]$ on the relevant scales, including the one-step endpoints in the indices $i,j$. Divide (7) by $t=t_{ijk}$. Apart from $\lambda/t$, the upper bound becomes
$$
 (1+m)[g_x((1+m)t)-g_x(t)]
 -m[g_x(mt)-g_x(t)]+g_x(t)-g_{x+t}(t).
$$
For each fixed $k$, average in $i,j$ and the random integers. The first two differences telescope in $j,i$, at a combined cost at most $9/N$. The last difference telescopes in the single integer $n_{ijk}$ when all other integers are fixed, costing at most $3/N$. Therefore
$$
 \mathbb E\frac{\Delta_{Q_x+(0,mt)}(t)+\lambda}{t}
 \le 12/N+2\lambda/(\tau_0\ell).
$$
The summands are nonnegative. Summing over all $k$ shows that for some common $x,i,j$ every $k$ has $b_{Q_x+(0,mt)}(t)\ge-\kappa t/8$, by (5).

Keep these $x,i,j$ fixed. Put $Q=Q_x$ and $\sigma(u)=F_Q(0,u)/u$. On the range used below, $1\le\sigma\le3$ by (6) and (3). There exists a $k$ for which $t=t_{ijk}$ satisfies
$$
 \sigma(mt+s)\ge\sigma(mt)-\gamma\qquad(t\le s\le Ht). \tag{9}
$$
Indeed start at $k=0$. If (9) fails and $k\le K-D$, round the offending $u=mt+s$ up to the next value $u'=m t_{ijk'}$ with $k<k'\le k+D$. Then $u\le u'<qu$ unless equality holds at the lower endpoint. By (3),
$$
 \sigma(u')\le\sigma(u)+2(q-1)+\lambda/u\le\sigma(u)+\gamma/2.
$$
The sampled value has dropped by more than $\gamma/2$. More than $4/\gamma$ such drops are impossible, and the choice of $K$ allows every step until success.

For that $t$ write $P=Q+(0,mt)$ and $\sigma=\sigma(mt)$. By (9) and (6),
$$
 F_P(0,s)\ge s\sigma-(s+mt)\gamma,\qquad
 F_P(s,0)\ge a(s+mt)-mt\sigma-e\ell.
$$
Since $s\ge mt$ and $\sigma\ge a-e\ell/(mt)$, these give $E_P(s)\ge\kappa s/4$ for $t\le s\le Ht$. For $s\ge Ht$ use (8). Thus in both cases $b_P(t)+E_P(s)\ge\kappa t/8$ for all required $s$.

### 2.3. Finding the approximately good segment

Here is an elementary construction of (6) with a uniform lower bound for $\ell$. Fix $e$ from Section 2.2. On an auxiliary grid of spacing $1/T$ in the triangle call $P$ good if $G(P)=F(P)-a(P_1+P_2)$ is no larger than $G(Q)$ at any coordinatewise successor $Q\ge P$ on the grid. Choose $T$ divisible by 16 and sufficiently large as specified below, then require $\lambda<(A-a)/(2T)$. The origin is good by (3).

Starting at the origin, choose at each step a minimizer of $G$ among all strict successors, meaning $Q\ge P$ and $Q\ne P$. It is good. The increase of $G$ is at most $2/T+\lambda\le3/T$ by comparing to an adjacent successor. Stop at the first point whose sum of coordinates is at least $1/16$. At this point $G\ge (A-a)/16-\lambda$. Consequently at least $cT/16$ distinct good times occur before the stopping time, where $c=(A-a)/4$, provided $\lambda$ is small enough. A time is the sum of the two coordinates. Each such time is a multiple of $1/T$. Join consecutive points linearly in the time parameter, including the last crossing, and restrict to $[0,1/16]$. Both coordinates are nondecreasing and sum to the time.

For a half-open subinterval $I$ aligned with the grid write $d_I$ for the increment of the first coordinate divided by the length of $I$. Put
$$
 H(I)=\frac{\#\{\text{chosen good times in } I\}}{T|I|}+\beta d_I^2,
 \qquad \beta=c/4.
$$
Divide $[0,1/16)$ into $M$ equal subintervals, then recursively divide each into $M$ children. Choose $M\ge 10^4/e$. The average child value of $H$ equals its parent value plus $\beta$ times the variance of the child slopes. Therefore the maximum $H_j$ at level $j$ is nondecreasing, starts at least at $c$, and is at most $1+\beta$.

Fix $\epsilon>0$ so small that $M\epsilon<c/4$ and $M\epsilon/\beta<(e/10^4)^2$. Take $J_0>(1+\beta)/\epsilon$ levels. For some $j<J_0$ one has $H_{j+1}\le H_j+\epsilon$. Choose a maximizing interval $I$ at level $j$ and set $\ell=|I|\ge\ell_*=1/(16M^{J_0})$. Every child has $H\ge H_j-(M-1)\epsilon$ by the average lower bound, hence has positive density of good grid times. The variance bound implies every child slope differs from $d_I$ by at most $\sqrt{M\epsilon/\beta}\le e/10^4$.

The straight chord of $I$ consequently stays within $2(e/10^4)\ell$ in the sum norm of the path at all child endpoints. Within a child both the chord and the path move by at most $\ell/M$ in the sum norm. Every point of the chord therefore lies within $\rho\ell$ of a good grid point, where $\rho\le 2e/10^4+2/M$. Swap the first and second coordinates if necessary so the first chord slope is at least $1/2$. The chord contains the required segment $Q_x$ of horizontal length $\ell/2$, with slope $0\le m\le1$.

To pass from a good grid point $Q'$ to (6) at a chord point $Q$, shorten the requested nonnegative increments by total at most $\|Q'-Q\|_1$ if needed to stay inside the triangle at $Q'$, then round the two increments down to the auxiliary grid. By comparing through a coordinatewise minimum, (3) implies
$$
 |F(U)-F(V)|\le 2\|U-V\|_1+2\lambda.
$$
The resulting loss in (6) is at most $12(\rho\ell+1/T+\lambda)$. Choose $T$ a multiple of $16M^{J_0}$ with $1/T\le e\ell_*/10^4$, then $\lambda_*$ sufficiently small for all preceding conditions, including $\lambda_*\le e\ell_*/10^4$. This proves (6). Interchanging the two coordinates does not affect the target (4), since $b$ and $E$ are symmetric in them.

The claim follows with $\tau=\tau_0\ell_*$ and $\omega=\kappa\tau/8$. All constants have been chosen in a finite order independently of the input function and its eventual partition mesh.

## 3. Connecting the two estimates

This section gives the details for using a single fixed mesh with the preceding finite arguments. The partition and normalization are those of the manuscript.

### 3.1. Density normalization

If the desired estimate fails, one can take arbitrarily small $r$ with list size at least $Jr^{-hA'}$, choosing
$$
 3/2<a<A<A'<\min(2,3/2+\zeta/h).
$$
For $r$ bounded below a finite cover gives $O(J)$ with a constant depending on that lower bound. Choose a box $R(U,W,UW)$, $U,W\le1$, $UW\ge r$, for which the population divided by $(UW)^{hA}$ is at least half the supremum. A fixed cover by unit boxes shows that its population $|X|$ is at least a fixed multiple of $Jr^{-hA'}(UW)^{hA}$. The ratio $UW/r$ must grow without bound. If bounded, splitting the horizontal and sheared vertical coordinates at widths $r/W$ and $r$ covers this box by boundedly many final boxes and gives $O(J)$, contradicting that lower bound.

Recenter and rescale by
$$
 (a,b,c)\longmapsto
 ((a-a_*)/U,\ (b-b_*-c_*(a-a_*))/(UW),\ (c-c_*)/W).
$$
The transformed test intercept is $(d+c a_*-b_*)/(UW)$, and residuals and shifts divide by $UW$. Maximality gives the bound
$$
 |X\cap R(u,w,uw)|\lesssim |X|(uw)^{hA}
 \quad (u,w\le1,\ uw\ge r/(UW)). \tag{10}
$$
Fix a sufficiently large integer $M_0$ depending only on the constants of Section 2. Take $\delta=2^{-M_0 k}$ with
$$
 r/(UW)\le\delta<2^{M_0}r/(UW).
$$
Then $\delta$ can be taken arbitrarily small, every product scale at least $\delta$ satisfies (10), and the test residual lower bound is at least $c_0 2^{-M_0}\delta$. This constant loss is harmless with a fixed mesh.

### 3.2. Cell counts on one mesh

Use indices $p=(x,y,z)\in\mathcal D$ with coordinates multiples of $1/M_0$, and widths $(u,w,v)=(\delta^x,\delta^y,\delta^z)$. Partition $a,c$ into half-open coordinate cubes of widths $u,w$. With $c'$ the corner of the slope cube, partition $b-c'a$ into cubes of width $v$. Here $uw\le v$. Each cell lies in a fixed enlargement of the corresponding box about any of its flags. Each enlarged box meets boundedly many cells. Indeed there are boundedly many horizontal and slope cubes and the shear error across a horizontal cube is $O(uw)$. Splitting at smaller widths gives, for $p\le q$, at most $C\delta^{-h\|q-p\|_1}$ finer cells per coarse cell and at most $C$ coarse cells per fine cell. For the first assertion, within each finer horizontal and slope cube the finer vertical expression ranges over an interval or box of width $O(v)$ because the coarse shear discrepancy across that horizontal cube is at most $O(uw)$. Also any intersection of a $p$-cell and a $q$-cell meets $O(1)$ cells at $p\vee q$, by centering both boxes at a common flag. These estimates apply with fixed enlargements, including the enlargements in (10) by subdivisions at the original widths.

At each index the bounded region meets $O(\delta^{-3h})$ cells. Remove flags lying in any original cell of relative mass below $\delta^{4h}$. This loses $O_{M_0}(\delta^h)$ of the flags. Group the rest by dyadic ranges of their original cell masses at every mesh index. The number of groups is bounded by a fixed power of $1+\log(1/\delta)$, depending on $M_0$. Some group $Y$ has size at least $|X|/L_0$ for such a polylogarithmic $L_0$. For $p$ let $N_p$ be the number of cells meeting $Y$. Each occupied cell at $p$ contains at most $2|X|/N_p$ original flags by comparability of original masses, hence at most $2L_0|Y|/N_p$ members of $Y$.

Set $f(p)=(\log N_p-\log N_0)/(h\log(1/\delta))$. The covering estimates give both increment bounds in (3) with error $o(1)$ as $\delta\to0$ on this fixed mesh. Equation (10) and the size of $Y$ give $F(x,y)\ge A(x+y)-o(1)$.

To see submodularity, let $l=p\wedge q\in\mathcal D$. Choose a random member of $Y$. Its $l$-cell has population at least $|Y|/(4N_l)$ with probability at least $3/4$. The expected number of occupied $p$-cells meeting its $l$-cell is at most $C L_0 N_p/N_l$. This follows by summing over $l$-cells using their mass bound and the bounded number of $l$-cells per $p$-cell. The same holds for $q$. By Markov's inequality there is a large $l$-cell with both occupied counts within a fixed factor of these upper bounds. Its points lie in at most $C L_0^2N_pN_q/N_l^2$ cells at the maximum index. The upper mass bound on those cells gives $N_{p\vee q}N_l\lesssim L_0^3 N_pN_q$. Taking logarithms proves the second part of (3) with error $o(1)$.

Extend $f$ by rounding each index coordinate up to the mesh. This preserves membership in $\mathcal D$, comparable pairs, coordinatewise minima and maxima. The errors in the increment bounds increase by at most $3/M_0$. For $F(x,y)$ let $x_-,y_-$ be the horizontal parameters rounded down. The triple $(x_-,y_-,x_-+y_-)$ lies coordinatewise below the rounded-up triple. Crucially $x_-+y_-\le1$, even on the boundary $x+y=1$, so (10) applies. Comparing these triples using the lower increment bound gives $F(x,y)\ge A(x+y)-2A/M_0-o(1)$. Thus (3) holds with tolerance $O(1/M_0)+o(1)$. Choose $M_0$ large enough for Section 2 and then $\delta$ small enough for the remaining errors. Apply (4) and round $P,t$ down to the mesh. All quantities in (4) change by $O(1/M_0)+o(1)$, by the increment bounds comparing through a maximum in $\mathcal D$. For the slightly larger interval of $s$ after rounding, project to the old interval before comparing. Increasing $M_0$ in the initial choice if necessary, we have $t\ge\tau/2$ and margin at least $\omega/2$. In particular $L'=1-x-y$ exceeds $t$ by a fixed positive amount.

### 3.3. One local cell and the contradiction

Set $p=(x,y,x+y)$. The same random-cell argument used for submodularity, now for every mesh $q\ge p$ at once, gives a $p$-cell $Z$ of mass at least $1/(4N_p)$ in $Y$ meeting at most $C_{M_0} L_0 N_q/N_p$ cells of each such index. Rescale this cell with horizontal and slope factors $\delta^x,\delta^y$, as in Section 3.1, using its cube corners. If the corner in the vertical coordinate $b-c'a$ is $b'$, center at $b_* = b'+c'a_*$. The local exact flags and test lines are in a bounded set. Every test shift is $O(\delta^{L'})$, and all test residuals are at least $c'\delta^{L'}$ for a fixed $c'>0$.

For each admissible local mesh index $(u,v,w)$, the corresponding global index is $p+(u,v,w)$. The rescaling carries boxes to boxes exactly. The occupied local count is at most $\delta^{-h f_P(u,v,w)-o(1)}$ and the mass of each local cell is at most $\delta^{h f_P(u,v,w)-o(1)}$ by the original cell mass bound and the size of $Z$. Constants for fixed enlargements are included in the $o(1)$ exponents.

Let $\mu,\nu$ be the empirical point and test-line distributions of $Z$. At a mesh parameter $s\in[t,L']$, a point ball of radius $\delta^s$ corresponds to a bounded enlargement of a local box of widths $(\delta^s,1,\delta^s)$. A ball in slope and test intercept corresponds to widths $(1,\delta^s,\delta^s)$, since the true shift is $O(\delta^{L'})$. Thus
$$
 m_\mu(\delta^s)\le\delta^{h F_P(s,0)-o(1)},\qquad
 m_\nu(\delta^s)\le\delta^{h F_P(0,s)-o(1)}.
$$
At intervening parameters use the next larger mesh radius and incur an extra $O(1/M_0)$ exponent error. The estimates continue to hold after rounding the sites and test lines as in Section 1.

At the starting radius $r_*=\delta^t$ partition the original local point and test-line spaces into cubes of side $r_*$. Their occupied counts $N_\mu,N_\nu$ are at most $\delta^{-hF_P(t,0)-o(1)},\delta^{-hF_P(0,t)-o(1)}$ respectively, by the same comparisons. A joint point and line cell has mass at most $\delta^{h f_P(t,t,t)-o(1)}$ because the point and slope are fixed to $O(r_*)$. Discard joint cells whose point or line cube has less than a quarter of its respective mean mass. At least half the flags survive. Hence there are at least $\tfrac12\delta^{-h f_P(t,t,t)+o(1)}$ surviving joint cells. Every cross pair between a surviving cell's two marginal cubes has residual at most a fixed multiple of $r_*$, since the cell contains an original flag with shift $O(\delta^{L'})$ and all coordinates are bounded. This holds even after the rational rounding. Choose $L$ in Section 1 to cover this fixed multiple. Distinct joint cells yield disjoint ordered pairs of indices, and the two marginal distributions have retained their original masses. Consequently
$$
 B(r_*)\ge
 \frac{r_*^{-h}}{32N_\mu N_\nu}\delta^{-h f_P(t,t,t)+o(1)}
 \ge \delta^{-h b_P(t)+o(1)}.
$$

All mesh radii are dyadic by the choice of $\delta$. Starting at $r_*$, halve until the radius first lies below a fixed sufficiently small multiple of $c'\delta^{L'}$. Every residual then exceeds the support cutoff, including the translations and the rational rounding, so the terminal incidence average is zero. The square root of the logarithm in (1) contributes only a vanishing exponent. For each halving at radius $\delta^s$, (1) gives a change of at most
$$
 \delta^{h E_P(s)-O(1/M_0)-o(1)}.
$$
For the bounded number of extra steps below $\delta^{L'}$, use the mass bounds at $L'$ and absorb the fixed factors into $o(1)$. Choose the initial mesh fine enough that the displayed mesh error is less than $h\omega/8$. The positive margin of at least $\omega/2$ in (4) makes the sum of all $O(1+\log(1/\delta))$ changes smaller than the starting lower bound for sufficiently small $\delta$. This contradiction proves the desired estimate.

## 4. What the Lean proof simplifies

The preceding argument records the route used for the independent review. The proof in SharpIncidence.lean implements the same conclusion with the following changes.

### 4.1. Fixed constants and a finite stopping argument

Take $U=1+A+C_0$ when the coordinate bound is $A$. Divide $a,c$ by $U$ and $b,d$ by $U^2$. Keep $r$ unchanged. In the rescaled coordinates the allowed gap is $r/H$ with $H\ge 1$ fixed sufficiently large. Every product box pulls back to an enlarged sheared box. Subdivision at the original widths divided by two costs only a fixed factor in $J$. See Wide.lean.

Thin the list by forbidding pairs close in both horizontal coordinates and both exact residuals. A dyadic cover costs $O(J(1+\log(1/r)))$ per chosen flag. The elementary grid estimate on such a sparse list is polynomial independently of the test lines. For any exponent $a$ strictly above the target coming from a hypothetical failure, zoom into a product box violating the density bound. Each zoom more than doubles $n r^a$, where $n$ is the current population, and preserves sparsity and the residual allowance $H$. This quantity cannot exceed the initial population. The procedure therefore stops. The polynomial bound rules out stopping at a fixed positive scale along a sequence of violations. See SparseAt.lean, RoughAt.lean, Zoom.lean, Density.lean and Rich.lean.

### 4.2. Uniformity without deleting small cells

The original populations of occupied cells are positive integers bounded by the polynomial list size. Put each index in a bin according to the integer base-two logarithm of its cell population at every member of a fixed finite menu. Some common class loses only a power of a logarithm in size. A fine enough finite menu gives the desired uniformity at every real scale by the two covering inequalities. Refining the three coordinates costs a factor controlled by their total displacement. This lets the proof use the actual occupied count even between menu indices. The additive constant at the origin cancels. See Profiles.lean, Balanced.lean, AllCells.lean, Uniform.lean and CellsRay.lean.

### 4.3. A segment from approximate minimizers

Use successors separated by at least a fixed small step in the sum of the coordinates. At each step approximately minimize $F(x,y)-a(x+y)$ over those successors. The chosen point is approximately good for all of its successors by inclusion. The increase is bounded by comparison with one admissible short step. The strict lower exponent gap keeps this finite chain near the origin.

Parametrize by step number. A jump can have large speed in this parametrization. Use the sum of the bounded convex scores $(1-u)_+^2$ for the two coordinate speeds on chords. A near-maximal score on a sufficiently long interval forces its interior splits to have small convexity loss. This gives a nearly straight chord, and the approximate goodness transfers to a segment with a uniform positive lower length. The later averaging uses the same distribution of horizontal translates for all the scales. The final choice minimizes a slope with a small linear penalty. See RayChain.lean, RayChord.lean, RayNear.lean, RaySegment.lean and RaySlope.lean.

### 4.4. A single intermediate radius

Select one large base cell with upper counts for just the two starting marginal refinements. Later radii only need upper mass bounds. Those follow from the global bounds and the size of the chosen cell. Rational approximation moves each residual by at most half the terminal gap. A common finite lattice handles the two-point translations. The rational starting radius can lie between half the desired radius and the desired radius. The product of the number of halvings and the square root of the shell count is absorbed into a fixed positive exponent loss.

In the formal proof the selected scales force $b+E>6\eta$ for every admissible intermediate radius. The lattice calculation produces one such radius with $b+E\le 6\eta$. The six units of loss cover one fixed constant, one local radius factor and four factors from mass regularization. See Heavy.lean, CellsStep.lean, CellsRaw.lean, Dyadic.lean, Radii.lean, Failure.lean and LogGap.lean. The argument allows arbitrarily small exponent losses and gives no endpoint constant.
