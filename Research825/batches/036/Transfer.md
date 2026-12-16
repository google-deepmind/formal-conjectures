# De Giorgi · Transfer audit for 229, 230 and 231

16 December 2026 · [229](229.md) · [230](230.md) · [231](231.md) · [Indexed definitions](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Paper/DeGiorgi.lean#L57-L95)

## What transfers

The parameter n is positive by the section instance. The equation is $\Delta u=u^3-u$ on the whole Euclidean space, with $u$ bounded and twice continuously differentiable. Strict positivity of the derivative in coordinate zero gives strict increase on every line in that direction.

There is a range issue. The papers assume $-1<u<1$. To prove it, maximize $u(x)-\varepsilon |x|^2$ for $\varepsilon>0$. Boundedness gives attainment at $x_\varepsilon$. Comparison with each fixed x shows $u(x_\varepsilon)\to\sup u$ as $\varepsilon\downarrow0$. At the maximum
$$
 u(x_\varepsilon)^3-u(x_\varepsilon)=\Delta u(x_\varepsilon)\le 2n\varepsilon.
$$
Hence $\sup u\le1$. Apply the same argument to $-u$. Equality at a point in either bound contradicts strict increase on the coordinate line. This proof needs no uniform directional limits.

To use an ambient theorem in dimension $m\ge n$, send the increasing coordinate to the last coordinate of $\mathbb R^m$ and the remaining coordinates to distinct other axes. Extend u by ignoring the added variables. The Laplacian is unchanged since all new second derivatives vanish. The extended solution is classical with strictly positive last derivative. If the theorem gives
$$
 U(X)=g(e\cdot X-c),\qquad g(t)=\tanh(t/\sqrt2),
$$
then the unused components of e are zero by injectivity of g. Restriction gives $u(x)=g(a\cdot x-c)$ for a unit vector a whose first component is positive. For any attained value y take $u(p)=y$. The fiber is **exactly** $p+\ker(a\cdot -)$, with direction of real dimension $n-1$ by rank-nullity. An arbitrary hyperplane section might have the wrong dimension. The nonzero retained coordinate rules that out here.

## Which theorem can be used

* **230.** [Liu, Luo, Wang, Juncheng Wei, Yong Wei and Wu, Theorem 1.2](https://arxiv.org/pdf/2609.21680#page=4) and independently [Chan, Fernández-Real, Figalli, Florit-Simon and Serra, Corollary 1.2](https://arxiv.org/pdf/2609.30194#page=3) give this conclusion at $m=4$. Their stable three-dimensional results are inputs to the monotone four-dimensional results. [Farina, Answer 7](https://arxiv.org/pdf/2611.01088#page=4) also identifies these two papers. This supports an external affirmative answer, including the range conversion above.
* **229 and 231.** [OpenAI, Theorem 1.1](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/De-Giorgis-conjecture-in-dimension-eight-September-26-2026/build/sections/00-introduction.tex) claims precisely the required endpoint at $m=8$. Its truth would suffice for both IDs. A key input to that argument is stable rigidity in dimension seven **without** an energy-growth assumption. [Farina's introduction and references 13–14](https://arxiv.org/pdf/2611.01088) explicitly set the OpenAI manuscript aside as unverified. Item 4 on page 5 instead treats an energy-restricted case. This audit found no independent certification of the unrestricted endpoint. No error in that manuscript is inferred.
* **Submission status.** Wentao Li's [PR 9379](https://github.com/google-deepmind/formal-conjectures/pull/9379) at [20805da](https://github.com/google-deepmind/formal-conjectures/pull/9379/commits/20805da8764c8e825560cb4da58fe1f157c1d3e2) follows the [review](https://github.com/google-deepmind/formal-conjectures/pull/9379#pullrequestreview-6214043226). Despite its broad title, the diff only proposes changing the category for dimension four. This is a third-party status and literature update. Neither this note nor that diff supplies a Lean proof of the PDE.

## Reducing the energy condition to either end

Here is a quantitative way to locate the missing bound. Use $n\ge2$, write $x=(z,t)$ with t the increasing direction, $W(s)=(1-s^2)^2/4$, and integrate $\frac12|\nabla u|^2+W(u)$ to define energy E. Set $Q_R=B_R^{n-1}\times(-R,R)$. The limiting profiles $v_\pm(z)=\lim_{t\to\pm\infty}u(z,t)$ exist by monotonicity. Standard interior elliptic estimates applied on translated unit balls give $M=\sup|\nabla u|<\infty$ and local compactness of the translates in $C^2$. Indeed bounded forcing first gives interior $W^{2,p}$ bounds with $p>n$, then the polynomial nonlinearity gives Hölder bounds for the forcing and interior Schauder estimates. Pointwise uniqueness identifies each limiting translate with the corresponding t-independent profile.

For $u_s(z,t)=u(z,t+s)$, integration by parts cancels the interior term by the equation. Thus
$$
 \frac{d}{ds}E(u_s,Q_R)=\int_{\partial Q_R}(\partial_\nu u_s)(\partial_t u_s).
$$
Integrating along either half-line, the absolute value of the integrated flux is at most $2M|\partial Q_R|$ because $\partial_tu_s$ is positive with integral at most two at each boundary point. Passing to each limit gives
$$
 |E(u,Q_R)-2R\,E(v_\pm,B_R^{n-1})|\le 2M|\partial Q_R|.
$$
Consequently the natural bound $E(u,B_R^n)=O(R^{n-1})$ holds if and only if either one of the two ends has energy $O(R^{n-2})$, and then both do. Here $B_R^n\subset Q_R\subset B_{\sqrt2 R}^n$. In particular the energy difference between the ends on the transverse ball is $O(R^{n-2})$. The estimate alone permits two large energies growing together.

The ends are stable. Differentiating the equation gives a positive solution $w=\partial_tu$ of the linearized equation. For compactly supported smooth tests the quadratic form equals $\int w^2|\nabla(\phi/w)|^2$ by integration by parts. Pass the original quadratic-form inequality to the translates' limits. Testing with $\psi(z)\eta(t/L)$ for fixed nonzero compactly supported smooth $\eta$, dividing by L and sending L to infinity gives transverse stability. Thus for $n=5$, for example, [Liu et al., Theorem 1.2 on sheeting and rigidity](https://arxiv.org/pdf/2610.08499#page=4) applies directly to the **full** stable solution if one can prove the transverse cubic energy bound at just one end. The theorem requires that growth input. Monotonicity alone has supplied the flux comparison but has not supplied the growth input here.

This is a written transfer check and reduction, with no assertion of novelty. The source theorems were compared at statement level. Their complete analytic proofs and the Mathlib transport remain unchecked in Lean.
