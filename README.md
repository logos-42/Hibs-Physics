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

## 1.5 Core derivation: from postulates to levitation

This is the shortest closed chain in the theory. The detailed route is in §2.
The reader only needs to keep five ideas: **light speed is a property of space,
mass is anchoring, gravity is flow non-uniformity, anti-gravity is flattening
`Q_A`, and levitation requires \(\nabla\Phi=0\).**

### C0. Postulates

| Content | Formula | Anchor |
|---|---|---|
| Universal space-field speed | `|C| = c` | `SLS1` |
| Time = deviation from flow | \(d\tau^2=dt^2-dx^2/c^2,\ u=dx/dt-c\) | `SM1–SM3` |
| Mass = anchoring of internal motion | \(m^2=|\psi|^2,\ s>0\Rightarrow m>0\) | `MC1` |
| Electromagnetism = kinematics of `C` | \(E=-\partial_tC,\ B=\nabla\times C\) | `MS1–MS5` |
| Gravity = flow non-uniformity | \(\Phi=\tfrac12v^2,\ a=-\nabla\Phi\) | `SG11` |
| Anti-gravity = flattening | \(Q_A=0\iff\nabla\Phi=0\) | `GCA2` |
| Mass-cancellation progress | \(m_{\rm eff}=s(1-\mu)\) | `AMC1` |

These are starting assumptions. Do not present an interpretation layer as a
theorem derived from a deeper layer.

### C1. Time, mass and mass cancellation

\[
dx=c\,dt\Rightarrow d\tau^2=0,\qquad |dx|<c\,dt\Rightarrow d\tau^2>0
\]

So “time flow” is, in the interpretation layer, deviation from space flow.
Mass cancellation only rescales anchoring:

\[
m_{\rm eff}=s(1-\mu)
\]

\[
\mu=1\Rightarrow m_{\rm eff}=0\Rightarrow u=0\Rightarrow d\tau=0
\]

**Key distinction:** \(\mu=1\) means comoving / free fall, not levitation.

### C2. Electromagnetism and four forces

\[
E=-\partial_tC,\qquad B=\nabla\times C
\]

\[
\partial_tB=-\nabla\times E,\qquad
\partial_tE=c^2\nabla\times B\iff\partial_t^2C=c^2\nabla^2C
\]

Flow momentum:

\[
P=m(C-v)
\]

Product rule:

\[
\frac{dP}{dt}=(dm)C+m(dC)-(dm)v-m(dv)
\]

The four channels are electric, nuclear, magnetic and gravitational/inertial.
Gravity and inertia share the same \(-m\,dv\) channel, so changing only \(m\)
does not change free-fall acceleration.

### C3. Gravity and anti-gravity

Gordon metric and weak-field GR:

\[
1-\frac{v^2}{c^2}=1-\frac{2\Phi}{c^2}
\Rightarrow\Phi=\tfrac12v^2
\Rightarrow a=-\nabla\Phi
\]

Regional fluctuation:

\[
Q_A(v)=\sum_{i\in A}(v_i-\bar v_A)^2
\]

Repository criterion:

\[
Q_A=0\iff A\text{ has constant flow}\iff\nabla\Phi=0\iff\text{gravity off}
\]

So anti-gravity is not negative gravity; it is:

\[
\boxed{Q_A\to0}
\]

Flattening cost (`AMC3`):

\[
E_{\rm flatten}=\tfrac12\kappa g^2
\Rightarrow g\to g/2\Longrightarrow E\to E/4
\]

### C4. \(\mu\) dynamics and precise modulation

\[
\eta=1-\frac{Q_A(v)}{Q_A(v_0)},\qquad
\mu_{n+1}=\mu_n+\eta(1-\mu_n)
\]

Let \(\delta_n=1-\mu_n\). Then:

\[
\delta_{n+1}=(1-\eta)\delta_n
\Rightarrow
\mu_n=1-(1-\eta)^n(1-\mu_0)
\]

For \(0<\eta<1\), \(\mu=1\) is unreachable in finite steps. For a target
\(\mu_T<1\):

\[
\eta_{\rm ctrl}=
\begin{cases}
0,&\mu\ge\mu_T\\[1mm]
\min\left(\eta_{\rm inj},\dfrac{\mu_T-\mu}{1-\mu}\right),&\mu<\mu_T
\end{cases}
\]

\[
\eta_{\rm final}=\frac{\mu_T-\mu_n}{1-\mu_n}
\]

### C5. Why a double ring gives \(\eta=1\)

\[
\Gamma=vL=v\,2\pi R
\]

Reverse circulation (`DR2b`):

\[
\Gamma_1+\Gamma_2=0
\Rightarrow v_1R_1=v_2R_2
\]

Same radius and equal opposite current:

\[
R_1=R_2,\ |I_1|=|I_2|
\Rightarrow C_1+C_2=0
\Rightarrow Q_A(C_1+C_2)=0
\Rightarrow \eta=1
\]

Repository anchor:

\[
Q_A(\text{single ring})=3.6875\times10^2,\quad
Q_A(\text{cancelled pair})=0,\quad \eta=1
\]

Different radii (e.g. \(R_{\rm Cu}=0.60\,\mathrm m,R_H=0.35\,\mathrm m\))
give \(\eta=-20.5\). **Radius mismatch kills anti-gravity.** Axial separation
\(d\gtrsim0.13\,\mathrm m\) also gives \(\eta\le0\).

### C6. Levitation condition

\[
a=-\nabla\Phi
\]

If \(\nabla\Phi\neq0\), the object still has free-fall acceleration relative to
the ground. With only \(\mu\) changed:

\[
F=m_{\rm eff}g,\quad m_{\rm inertia}=m_{\rm eff}
\Rightarrow a=g
\]

Weightlessness is not levitation. Levitation requires:

\[
\boxed{Q_A\approx0\Rightarrow\nabla\Phi\approx0\Rightarrow a\approx0}
\]

An object initially at rest remains at rest. Levitation does not require the
payload to reach \(\mu=1\), avoiding \(d\tau=0\) time freeze.

### C7. Experimental standard and minimum field source

The repository now has a basic-component experiment design and field-source
path:

- source: same-radius counter-circulating coils;
- drive: 5–12 V H-bridge + MCU/PWM;
- readout: current, frequency \(R_{ci}\), or residual acceleration;
- verdict:

\[
R_{ci}=\frac{1}{1-\mu}-1
\]

If \(R_{ci}>3\sigma\), proceed to calibration. If \(R_{ci}\approx0\) at
\(\delta=10^{-4}\), H1 is falsified and the device line stops.

### C8. One-line main chain

\[
\boxed{
|C|=c
\Rightarrow m=\text{anchoring}
\Rightarrow \Phi=\tfrac12v^2
\Rightarrow Q_A=0
\Rightarrow \eta\to1
\Rightarrow \mu\to1
\Rightarrow m_{\rm eff}\to0
}
\]

\[
\boxed{
Q_A\approx0\Rightarrow\nabla\Phi\approx0\Rightarrow a\approx0\Rightarrow\text{levitation}
}
\]

Two things must not be confused:

\[
\boxed{\mu\to1\text{ is mass cancellation, not levitation}}
\]

\[
\boxed{Q_A\to0\text{ is levitation}}
\]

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
