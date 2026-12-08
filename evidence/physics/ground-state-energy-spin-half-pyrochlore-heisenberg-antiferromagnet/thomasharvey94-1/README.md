# Spin-½ Heisenberg antiferromagnet on the pyrochlore lattice

The certificate encloses the thermodynamic ground-state energy per site at unit exchange. The upper endpoint improves the exact replay of [PR 222502](https://github.com/lefttosolve2/open-math-agents/pull/222502), which prints −0.485162451. A tighter upper bound gives numerical many-body calculations a reproducible variational benchmark for this frustrated quantum magnet.

## Periodic geometry and trial state

The checker uses the integer-coordinate pyrochlore representation and periodic tiling from [PR 222502](https://github.com/lefttosolve2/open-math-agents/pull/222502), based on [PR 219244](https://github.com/lefttosolve2/open-math-agents/pull/219244). It verifies the partition modulo the translation lattice, the 24-spin internal graphs, and the complete nearest-neighbour list. Each ring contact is a quartet of bonds between two-spin endpoints. Each four-ring cell has 96 spins.

Use the ring vacuum and mutually orthogonal partner labels of PR 222502. For each graph edge (e), a finite packet (phi_e) excites both rings using the labels assigned to their mutual contact. The trial state in a finite union of cells sums over all matchings, tensoring these packets on the matched pairs and the normalized ring vacuum on monomers. Two different matchings give orthogonal states. Each packet is invariant under simultaneous spin flip and has total magnetization zero, so each spin has zero one-point expectation. The same symmetries hold for the ring vacuum.

For each edge let (G_e) be the packet Gram matrix, (B_e) its Hamiltonian matrix shifted by twice the ring vacuum energy, and (v_e) the vacuum-to-packet coupling. The checker chooses amplitudes (t_e) by rounding a numerical solution of

\[
(B_e+\lambda_e G_e)t_e=-v_e
\]

to integer multiples of (2^{-27}). The edge-dependent rational shifts were selected by minimizing a cavity approximation to the matching-state energy and then rounding the shifts to four decimal places. The positive shift controls the norm cost associated with occupying both endpoints of an edge. The optimization and floating-point solves only select trial amplitudes. All subsequent energy arithmetic evaluates those amplitudes exactly.

## Thermodynamic upper bound

Write (w_e=t_e^\mathsf{T}G_e t_e) for the packet norm squared and (c_e=2 v_e^\mathsf{T}t_e+t_e^\mathsf{T}B_et_e) for its energy correction. The finite trial norm is the weighted matching partition function (Z(G)) at activities (w_e). A local Hamiltonian term can connect different matchings only when they differ by adding or removing their common edge. On a fixed matching, an inter-packet bond has zero expectation by the one-point identities. Combining these facts gives the exact energy

\[
|V(G)|E_{\rm ring}+\sum_{e=\{u,v\}} c_e\,\frac{Z(G-u-v)}{Z(G)}.
\]

The vacancy probability (p_G(u)=Z(G-u)/Z(G)) satisfies

\[
p_G(u)=\left(1+\sum_{v\sim u}w_{uv}p_{G-u}(v)\right)^{-1}.
\]

Each (c_e) is checked to be negative, so a lower bound on (p_G(u)p_{G-u}(v)) gives an upper bound on that edge's correction. The recursion alternates lower and upper enclosures and rounds outward on a (2^{-44}) grid. At the cutoff it uses (p_{G'}(v)\geq 1/(1+\sum_{x\sim v}w_{vx})) for every induced graph (G'), which follows from (p_{G'-v}(x)\leq 1). Inserting that starting inequality into the recurrence gives both cutoff bounds. Only a bounded neighborhood is needed for each contact. In increasing periodic-cell boxes the boundary fraction vanishes and the finite number of physical contact types determines the bound per 96 sites. Rayleigh–Ritz and the stated thermodynamic limit establish the upper bound.

The checker obtains all local matrix elements in the bit basis using integer spin matrices. For every integer dot product, a bound on the dimension, input amplitude and operator row sum proves that the sum of absolute term magnitudes is below (2^{62}), so all signed integer partial sums fit. The final output rounds the thermodynamic upper bound upward to nine decimal places.

## Lower endpoint

For each site take the two tetrahedra meeting there. Give the six bonds touching the shared site weight (3/8), and the six bonds within the two outer triples weight (1/8). Summing these hourglass operators over sites counts every bond twice at each weight and reproduces the Hamiltonian. The two triple spins are each (1/2) or (3/2). The checker enumerates their allowed combined spin and its coupling to the shared spin and evaluates the corresponding Casimir expression. Its minimum is (-9/16), which passes to the thermodynamic limit. This construction is also used in PR 222502 and is described by [Kránitz and Penc](https://arxiv.org/abs/2601.07800).
