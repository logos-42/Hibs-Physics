# ProjectionPhysics — Flowing-Space Unified Theory

> **Status anchor (2026-12-02).** The main line is no longer the early HIBS
> hidden-space projection program; that material is archived as a source and
> comparison object. The current theory is **flowing-space unification**:
> the space field `C` is the single dynamical field with `|C| = c`; mass is
> anchoring of internal motion to space flow; time is deviation from that flow;
> gravity is flow non-uniformity; electromagnetism is kinematics of `C`;
> discrete spectra, gauge structure and anti-gravity control are derived layer
> by layer from this ontology.
>
> **Wording update (2026-12-02).** This repository is no longer described as
> “having no new physics”. The correct statement is: **there are
> framework-internal new-physics mechanisms and falsifiable structural
> predictions** — compact hidden-fiber half-modes, plane/normal weight bridges,
> `Q_A → μ` anti-gravity control, lattice mass-gap mechanism, field speed
> `c + v_flow` — and they actively drive the theory forward.
>
> **Experimental standard.** An anti-gravity field has a basic-component
> implementation and test design: a same-radius counter-wound coil pair realizes
> the field source (`Q_A → 0`), and \(R_{ci}=1/(1-\mu)-1\) tests the mass response.
> PCB coils + 5–12 V H-bridge + MCU/PWM + current/frequency/acceleration readout
> are sufficient for the field source and closed loop. Whether a target \(\mu\) is
> reached is decided by measurement, not asserted by the design.

- [中文版](README.zh-CN.md)
- [Wiki index](docs/wiki/index.md)
- [Current status](docs/wiki/current-status.md)
- Papers: [paper/](paper/), [paper2/](paper2/), [paper3/](paper3/), [paper4/](paper4/)
- License: [MIT](LICENSE)

---

## 0. Read this first

1. Do **not** learn the current theory from the pre-2026-09 README text. The old
   “Image/Kernel representation completeness” program is archived, not current.
2. Read the top of `docs/wiki/current-status.md` first: it contains the latest
   sessions and their honest boundaries.
3. To derive the theory yourself, follow §2 below. Each step gives the intuition,
   the equations, the Lean/script anchor and the boundary.
4. For every claim, ask which layer it belongs to: **algebraic identity**,
   **structural correspondence**, **numerical agreement**, or **conceptual
   reinterpretation**. This repository does not present the fourth layer as the
   first.

---

## 1. The unified claim in one block

```text
Space field C moves at c
  → matter = anchoring of internal motion to C (mass)
  → time = deviation from C (dτ)
  → electromagnetism = kinematics of C (E=-∂tC, B=∇×C)
  → gravity = non-uniformity of C (Φ=½v²)
  → charge = divergence source of C
  → four forces = product-rule channels of P=m(C-v)
  → discrete spectra = phase closure / winding / lattice fluctuation
  → anti-gravity = flattening Q_A→0, giving μ→1 and m_eff=s(1-μ)→0
```

The unification is not “four forces forced into one equation”. It is one space
field read at different layers.

---

## 2. Manual derivation route

### Step 0 — Fix the postulates

| ID | Postulate | Anchor |
|---|---|---|
| SLS1 | The space-field speed is universal: `|C| = c` | `SpaceLightSpeed.lean`, `theory-space-light-speed.md` |
| SLS2/SM3 | Matter deviates from space flow; comoving ⇒ `dτ = 0` | `SpaceMetric.lean`, `theory-space-metric.md` |
| MC1 | Mass = anchoring of internal motion: `m² = |ψ|²` | `MinimalCoreMathlib.lean`, `theory-minimal-core.md` |
| MS1–MS5 | `E = -∂t C`, `B = ∇×C`; Maxwell equations follow from the wave equation of `C` | `MaxwellSpace.lean`, `theory-maxwell-space.md` |
| GQF1–GQF2 | `P = m(C-v)`, `dP/dt = (dm)C + m(dC) - (dm)v - m(dv)` | `theory-qft-flow.md` |
| SG11 | Gordon weak-field matching gives `Φ = ½v²` | `SpaceGravity.lean`, `theory-gravity-conservation.md` |
| GCA2 | `Q_A = 0 ⇔ ∇Φ = 0 ⇔ gravity off in A` | `GravityControl.lean`, `theory-gravity-control-algebra.md` |
| AMC1/TD7 | `m_eff = s(1-μ)`, `μ_{n+1} = μ_n + η(1-μ_n)` | `MassCancellation.lean`, `MuFieldCoupling.lean` |

### Step 1 — Derive time from light speed

\[
d\tau^2 = dt^2 - \frac{dx^2}{c^2}
\]

- Comoving / photon: \(dx = c\,dt \Rightarrow d\tau^2 = 0\).
- Massive matter: \(|dx| < c\,dt \Rightarrow d\tau^2 > 0\).
- Interpretation: time flow = deviation from space flow.

**Boundary.** The algebra is standard Minkowski geometry; the novelty is only
the interpretation.

### Step 2 — Derive mass and mass cancellation

\[
m^2 = |\psi|^2,\qquad \psi\ne0 \Rightarrow m>0
\]

Anti-gravity reduces anchoring by \(\mu\):

\[
m_{\rm eff}=s(1-\mu)
\]

Therefore:

\[
\mu=1 \Rightarrow m_{\rm eff}=0 \Rightarrow u=0 \Rightarrow d\tau=0
\]

This is **comoving / free fall**, not levitation. Levitation needs Step 5.

### Step 3 — Derive electromagnetism

Define:

\[
E=-\partial_t C,\qquad B=\nabla\times C
\]

Faraday is automatic:

\[
\partial_t B=-\nabla\times E
\]

Ampère–Maxwell is equivalent to the wave equation of \(C\):

\[
\partial_t E=c^2\nabla\times B
\iff
\partial_t^2 C=c^2\nabla^2 C
\]

**Boundary.** Charge quantisation and the numerical value of `e` remain inputs.

### Step 4 — Derive the four forces

\[
P=m(C-v)
\]

Product rule:

\[
\frac{dP}{dt}=(dm)C+m(dC)-(dm)v-m(dv)
\]

| Term | Readout |
|---|---|
| \((dm)C\) | electric channel |
| \(m(dC)\) | nuclear channel |
| \(-(dm)v\) | magnetic channel |
| \(-m(dv)\) | gravitational / inertial channel |

This is an algebraic identity; the physical names are interpretation.

### Step 5 — Derive gravity and anti-gravity

Gordon metric:

\[
g_{tt}=1-\frac{v^2}{c^2}
\]

Weak-field GR:

\[
g_{tt}=1-\frac{2\Phi}{c^2}
\]

So:

\[
\boxed{\Phi=\tfrac12v^2},\qquad a=-\nabla\Phi
\]

Anti-gravity is not “negative gravity”; it flattens flow fluctuation:

\[
Q_A(v)=\sum_{i\in A}(v_i-\bar v_A)^2
\]

Repository theorem:

\[
Q_A=0 \iff \nabla\Phi=0 \iff \text{gravity off in }A
\]

**Levitation condition is \(Q_A\approx0\), not just \(\mu=1\).**

### Step 6 — Derive controllable \(\mu\)

\[
\eta=1-\frac{Q_A(v)}{Q_A(v_0)},\qquad
\mu_{n+1}=\mu_n+\eta(1-\mu_n)
\]

Closed form:

\[
\mu_n=1-(1-\eta)^n(1-\mu_0)
\]

Finite-step control:

\[
\eta_{\rm ctrl}=
\begin{cases}
0,&\mu\ge\mu_T\\
\min(\eta_{\rm inj},(\mu_T-\mu)/(1-\mu)),&\mu<\mu_T
\end{cases}
\]

**Experimental standard.** H1 has an executable test in
`design-minimal-mu-experiment.md`: a basic coil / RF drive produces a time-varying
field and a frequency counter reads \(R_{ci}\). The field source itself is a
same-radius counter-circulating coil pair:

\[
\Gamma_1+\Gamma_2=0,\ R_1=R_2
\Rightarrow Q_A(C_1+C_2)\to0
\Rightarrow \eta\to1
\]

A basic PCB double coil + H-bridge + MCU implements the source and closed loop;
whether \(\mu\) enters the target window is decided by \(R_{ci}\).

### Step 7 — Derive discrete spectra and gauge structure

- Phase closure: \(e^{i\Delta}=1\Rightarrow\Delta\in2\pi\mathbb Z\).
- Projection \(P^2=P\) gives state generation / measurement.
- 2π vs 4π closure gives boson/fermion dichotomy.
- Link variables and windings give integer `N`.
- Non-Abelian link topology uses the determinant homomorphism.

Anchors: `theory-projection-algebra.md`, `theory-vibration-statistics.md`,
`theory-spin-statistics-connection.md`, `theory-yangmills-fourd.md`.

### Step 8 — Read “fast” and “instantaneous” correctly

- Medium layer: `c` is the space itself.
- Wave layer: \(v_{\rm ph}=\omega/k\), \(v_g=d\omega/dk\); generally unequal.
- \(k\to0\) gives unbounded phase speed, but \(\omega\to0\): zero bandwidth, not a channel.
- Drag-type effective speed \(c+v\) and hierarchy-type \(c_2=\text{ratio}\cdot c\) are distinct.
- `ratio = 1` means no new speed.

See `theory-aether-medium.md`, `theory-aether-band.md`, `theory-band-structure.md`.

### Step 9 — Current frontier: hidden fiber and neutrinos

State space:

\[
\mathcal S=(C,\theta,\mu)
\]

with hidden-fiber phase \(\theta\), charge \(q=D_xC\). Compact half-mode:

\[
m=2n+1\Rightarrow \theta=\frac{n+1/2}{R}
\]

**Proved:** structural skeleton, reversal involution, closure sign, zero divergence,
formal weight bridges.
**Not proved:** three-flavour count, PMNS numbers, CP phase, exact masses,
cross sections or weak chirality.

See the 2026-12-01/02 sessions at the top of `docs/wiki/current-status.md`.

---

## 3. Four-layer assessment

| Layer | Meaning | Example |
|---|---|---|
| 1 | Algebraic identity | product-rule four forces, closed-form \(\mu_n\), \(P^2=P\) |
| 2 | Structural correspondence | magnetic field as vortex marker, gravity as flow non-uniformity |
| 3 | Numerical agreement | Clifford tables, lattice Gauss law, some spectral ratios |
| 4 | Conceptual reinterpretation | time as deviation from flow, mass as anchoring |

The repository wording is now: **there is framework-internal new-physics
progress, plus a basic-component experimental design and field-source
implementation path**. Claims such as “anti-gravity has been experimentally
confirmed” or “experimental unification is complete” do not match the repository
consensus; nor does the claim that the project is merely a repackaging of old
concepts. For anti-gravity, basic coils implement the \(Q_A\to0\) field source,
\(R_{ci}\) decides \(\mu\), and TD/MAC gives the closed-loop law. Other
falsifiable structural predictions include the fermionic compact half-mode,
three-direction mass-weight bridges, the lattice mass-gap mechanism and
effective field speed `c + v_flow`.

---

## 4. Paper map

| Directory | Topic | Status |
|---|---|---|
| [paper/](paper/) | First unified framework: mass, information, four forces, photon, quantum relations | Historical, 2026-08-16 |
| [paper2/](paper2/) | Divergence, sink contraction, half-phase geometry: charge / anti-gravity / photon / spin ½ | Conditional chain, 2026-10-06 |
| [paper3/](paper3/) | Mass gap and self-interaction in flowing space | **v1.9 (2026-11-30)**; gap moved to §XII lattice theorem |
| [paper4/](paper4/) | Ontology in the vibrating coordinate frame | v1.1 with six-round adversarial corrections |

Each paper README describes files, structure, status and boundaries. Paper
directories do **not** replace the wiki as the current consensus source.

---

## 5. Layout and verification

```text
ProjectionPhysics/            main Lean modules (SLS/SM/SG/QFT/Gravity/Control...)
ProjectionPhysics/Explorations/  exploration modules (aether, neutrino, mu, fold...)
SpiralLattice/                core-Lean lattice theorems
paper/ paper2/ paper3/ paper4/ papers and compiled PDFs
scripts/                      verification / plotting / device calculations
docs/wiki/                    current consensus (wiki-first)
artifacts/                    generated reports and figures
```

```bash
python3 scripts/version_check.py
python3 scripts/wiki_check.py
python3 scripts/wiki_lint.py --strict=v2
python3 scripts/raw_manifest_check.py
python3 scripts/verify_all.py --fast
make test
```

---

## 6. Ten instructions for readers

1. Read `current-status.md` before any paper PDF.
2. For every formula, ask: postulate, identity, model choice or input?
3. Mass is not energy; it is anchoring. Time is deviation from flow.
4. Electromagnetism is not an independent field; it is kinematics of `C`.
5. Gravity is the gradient of \(\Phi=\tfrac12v^2\).
6. Anti-gravity is flattening `Q_A`, not negative gravity.
7. `μ=1` gives comoving / free fall; levitation additionally needs `Q_A≈0`.
8. Phase velocity, group velocity and drag speed are different quantities.
9. “Proved” in a paper means proved inside the framework, not that the standard
   Clay problem is solved.
10. The deepest open gap is still the second input: constants, `B_req` and
    experimental calibration of `η`.

---

*Cleaned 2026-12-02. Historical README content remains in git history and
`docs/wiki/log.md`; it is not current-mainline reference material.*
