module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

@[expose] public section

noncomputable section

/-!
# Legendre independence for quadrilateral tori

The p × q quadrilateral torus has vertices and faces indexed by ZMod p × ZMod q. Face
(i,j) contains the vertices (i,j), (i+1,j), (i,j+1) and (i+1,j+1). A realization puts the
four vertices of every face in one plane that contains no other vertex. Legendre's
condition asks that the differentials of the pq planarity equations are independent.
The theorems show that the 3 × 3 torus is the only exception.
-/

namespace Grid


/-- Homogeneous points and planes in space, and cyclic indices. -/
abbrev E := Fin 4 → ℝ

abbrev Cov := Module.Dual ℝ E

abbrev Ix (p : ℕ) := ZMod p

variable {p q : ℕ}

/-- Exact point-plane incidences. Any three corners of a face are independent:
two are an edge in an adjoining face, while the third is outside that plane. -/
def Proper (X : Ix p → Ix q → E) (H : Ix p → Ix q → Cov) : Prop :=
  ∀ i j k l, H i j (X k l) = 0 ↔ (k = i ∨ k = i+1) ∧ (l = j ∨ l = j+1)

/-- The two groups of coefficients of the incidence differentials, collected
by face (plane variables) and by vertex (point variables), respectively. -/
def Equilibrium (X : Ix p → Ix q → E) (H : Ix p → Ix q → Cov)
    (a b c d : Ix p → Ix q → ℝ) : Prop :=
  (∀ i j, a i j • X i j + b i j • X (i+1) j +
           c i j • X i (j+1) + d i j • X (i+1) (j+1) = 0) ∧
  (∀ i j, a i j • H i j + b (i-1) j • H (i-1) j +
           c i (j-1) • H i (j-1) + d (i-1) (j-1) • H (i-1) (j-1) = 0)

/-- Legendre independence in the incidence formulation. -/
def Free (X : Ix p → Ix q → E) (H : Ix p → Ix q → Cov) : Prop :=
  ∀ a b c d, Equilibrium X H a b c d → ∀ i j,
    a i j = 0 ∧ b i j = 0 ∧ c i j = 0 ∧ d i j = 0

/-- Some realization of the p × q torus has independent incidence differentials. -/
def Regular (p q : ℕ) : Prop :=
  ∃ (X : Ix p → Ix q → E) (H : Ix p → Ix q → Cov), Proper X H ∧ Free X H

end Grid

namespace Shape


/-- Points in space, quadruples of vertices, and coordinates of a placement. -/
abbrev Pt (R : Type) := Fin 3 → R

abbrev Quad (V : Type) := V × V × V × V

abbrev Coord (V : Type) := V × Fin 3

variable {V R : Type}

/-- Signed affine volume, using the three edge columns. -/
def tr [CommRing R] (x y z : Pt R) : R :=
  x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) +
  x 2 * (y 0 * z 1 - y 1 * z 0)

/-- Six times the signed volume of the tetrahedron on four vertices. -/
def vol [CommRing R] (X : V → Pt R) (q : Quad V) : R :=
  tr (X q.2.1 - X q.1) (X q.2.2.1 - X q.1) (X q.2.2.2 - X q.1)

/-- The directional differential of the determinant in a motion U. -/
def diff [CommRing R] (X U : V → Pt R) (q : Quad V) : R :=
  tr (U q.2.1 - U q.1) (X q.2.2.1 - X q.1) (X q.2.2.2 - X q.1) +
  tr (X q.2.1 - X q.1) (U q.2.2.1 - U q.1) (X q.2.2.2 - X q.1) +
  tr (X q.2.1 - X q.1) (X q.2.2.1 - X q.1) (U q.2.2.2 - U q.1)

/-- The unit motion of one coordinate. -/
def unitMove [CommRing R] (p : Coord V) (v : V) (k : Fin 3) : R := by
  classical
  exact if (v,k) = p then 1 else 0

end Shape

namespace AffineGrid
open Grid Shape

/-- Vertices, placements and one real number for each face. -/
abbrev Index (p q : ℕ) := Ix p × Ix q

abbrev Positions (p q : ℕ) := Index p q → Pt ℝ

abbrev Scalars (p q : ℕ) := Ix p → Ix q → ℝ

variable {p q : ℕ}

/-- The four corners of a face. -/
def square (f : Index p q) : Quad (Index p q) :=
  (f, (f.1+1,f.2), (f.1,f.2+1), (f.1+1,f.2+1))

/-- Each fourth corner is an affine combination of the other three. -/
def fits (x : Positions p q) (s t : Scalars p q) : Prop :=
  ∀ i j, x (i+1,j+1) = (1-s i j-t i j) • x (i,j) + s i j • x (i+1,j) + t i j • x (i,j+1)

/-- Exact incidences with the plane through the first three corners, and
the fourth corner in their affine span. -/
def Admissible (x : Positions p q) : Prop :=
  (∀ i j k l, tr (x (i+1,j)-x (i,j)) (x (i,j+1)-x (i,j)) (x (k,l)-x (i,j)) = 0 ↔
    (k = i ∨ k = i+1) ∧ (l = j ∨ l = j+1)) ∧ ∃ s t, fits x s t

/-- Rows are the planarity equations of the faces, and columns are the vertex coordinates. -/
def jac (x : Positions p q) : Matrix (Index p q) (Coord (Index p q)) ℝ :=
  Matrix.of (fun f c => diff x (unitMove c) (square f))

end AffineGrid

namespace GridBars


abbrev Node (p q : ℕ) := ZMod p × ZMod q

variable {p q n : ℕ}

def near (u a : ZMod n) : Prop := u = a ∨ u = a+1

/-- Vertex x lies on face y. -/
def B (x y : Node p q) : Prop := near x.1 y.1 ∧ near x.2 y.2

end GridBars

namespace AffinePrime
open Shape GridBars MvPolynomial

variable {V K R : Type} [Field K] [CommRing R] {p q : ℕ}

/-- The placement with the given coordinates. -/
def points (x : Coord V → R) (v : V) (k : Fin 3) := x (v,k)

/-- The other three corners of a face. -/
def east (f : Node p q) : Node p q := (f.1+1,f.2)

def north (f : Node p q) : Node p q := (f.1,f.2+1)

def far (f : Node p q) : Node p q := (f.1+1,f.2+1)

def cut (f v : Node p q) : Quad (Node p q) := (f,east f,north f,v)

def square (f : Node p q) := cut f (far f)

/-- The volume spanned by three corners of face f and a vertex v. -/
def det (x : Coord (Node p q) → R) (f v : Node p q) : R :=
  vol (points x) (cut f v)

/-- The ideal generated by the planarity equations of all faces. -/
def equations (p q : ℕ) (K : Type) [Field K] : Ideal (MvPolynomial (Coord (Node p q)) K) :=
  Ideal.span (Set.range (fun f => det X f (far f)))

/-- The plane of each face contains its own vertices and no others. -/
def exactLocus (x : Coord (Node p q) → R) : Prop := ∀ f v, det x f v = 0 ↔ B v f

/-- The Jacobian matrix of the planarity equations. -/
def jacobian (x : Coord (Node p q) → R) : Matrix (Node p q) (Coord (Node p q)) R :=
  Matrix.of (fun f c => diff (points x) (unitMove c) (square f))

/-- The generic point of the variety of a prime ideal. -/
abbrev genericPoint (P : Ideal (MvPolynomial (Coord (Node p q)) K)) [P.IsPrime]
    (i : Coord (Node p q)) := algebraMap _ P.ResidueField (X i : MvPolynomial _ K)

end AffinePrime

namespace Girth
open Module LinearMap

variable {E A V F K : Type} [Fintype E] [Field K]

/-- Every node has k incident edges with independent vectors. -/
def enough (u : E → A) (Z : E → Fin 4 → K) (k : ℕ) : Prop :=
  ∃ t : A → Fin k → E, (∀ i j, u (t i j) = i) ∧
    ∀ i, LinearIndependent K (fun j => Z (t i j))

variable [DecidableEq A]

/-- The weighted sum of vectors at each node. -/
def balance (u : E → A) (Z : E → Fin 4 → K) : (E → K) →ₗ[K] (A → Fin 4 → K) where
  toFun w := ∑ e, w e • (Pi.single (u e) (Z e) : A → Fin 4 → K)
  map_add' w z := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c w := by
    change (∑ e, (c * w e) • (Pi.single (u e) (Z e) : A → Fin 4 → K)) =
      c • ∑ e, w e • (Pi.single (u e) (Z e) : A → Fin 4 → K)
    simp only [Finset.smul_sum,mul_smul]

variable [DecidableEq V] [DecidableEq F]

/-- Weights on the incidences in equilibrium at every vertex and every face. -/
def stresses (v : E → V) (f : E → F) (X : V → Fin 4 → K) (Y : F → Fin 4 → K) :
    Submodule K (E → K) :=
  ker (balance v (Y ∘ f)) ⊓ ker (balance f (X ∘ v))

end Girth

namespace QuadTori

/-- For p, q ≥ 3 the torus is realizable, and it has a real realization of full rank unless p = q = 3. -/
theorem rank_classification (p q : ℕ) [NeZero p] [NeZero q] (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (∃ x : AffineGrid.Positions p q, AffineGrid.Admissible x) ∧
      ((∃ x : AffineGrid.Positions p q, AffineGrid.Admissible x ∧ (AffineGrid.jac x).rank = p * q) ↔
        ¬ (p = 3 ∧ q = 3)) := by
  sorry

/-- Every realization of the 3 × 3 torus has rank 8, one less than its number of faces. -/
theorem three_by_three_rank (x : AffineGrid.Positions 3 3) (hx : AffineGrid.Admissible x) :
    (AffineGrid.jac x).rank = 8 := by
  sorry

/-- The same dichotomy for points and planes in homogeneous coordinates. -/
theorem incidence_classification (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (∃ (X : Grid.Ix p → Grid.Ix q → Grid.E) (H : Grid.Ix p → Grid.Ix q → Grid.Cov), Grid.Proper X H) ∧
      (Grid.Regular p q ↔ ¬ (p = 3 ∧ q = 3)) := by
  sorry

/-- A stress on the 3 × 3 torus that vanishes at one incidence vanishes at all, so the stresses form a space of dimension at most one. -/
theorem three_by_three_stress (X : Grid.Ix 3 → Grid.Ix 3 → Grid.E) (H : Grid.Ix 3 → Grid.Ix 3 → Grid.Cov)
    (hX : Grid.Proper X H) (a b c d : Grid.Ix 3 → Grid.Ix 3 → ℝ) (h : Grid.Equilibrium X H a b c d) (h0 : a 0 0 = 0) :
    ∀ i j, a i j = 0 ∧ b i j = 0 ∧ c i j = 0 ∧ d i j = 0 := by
  sorry

/-- Over any field, the rank is generically full on every irreducible component whose generic point is a realization. -/
theorem component_rank {K : Type} [Field K] {p q : ℕ} [NeZero p] [NeZero q] (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hpq : ¬ (p = 3 ∧ q = 3)) (P : Ideal (MvPolynomial (Shape.Coord (GridBars.Node p q)) K)) [P.IsPrime]
    (hP : P ∈ (AffinePrime.equations p q K).minimalPrimes) (hx : AffinePrime.exactLocus (AffinePrime.genericPoint P)) :
    (AffinePrime.jacobian (AffinePrime.genericPoint P)).rank = p * q := by
  sorry

/-- If every boundary walk of the incidence graph has length at least l ≥ 12, the dimension of the stresses is bounded by the genus. In genus one there are none. -/
theorem girth_stress_bound {E V F T K : Type} [Fintype E] [Fintype V] [Fintype F] [Fintype T]
    [DecidableEq V] [DecidableEq F] [Field K] (v : E → V) (f : E → F) (X : V → Fin 4 → K) (Y : F → Fin 4 → K)
    (hv : Girth.enough v (Y ∘ f) 2) (hf : Girth.enough f (X ∘ v) 3) (l g h c : ℕ) (length : T → ℕ)
    (hl : 12 ≤ l) (hc : 1 ≤ c) (hg : h ≤ g) (h1 : 1 ≤ g)
    (euler : Fintype.card E + 2 * c = Fintype.card V + Fintype.card F + 2 * h + Fintype.card T)
    (total : ∑ t, length t = 2 * Fintype.card E) (long : ∀ t, l ≤ length t) :
    (l - 2) * Module.finrank K (Girth.stresses v f X Y) ≤ 2 * l * (g - 1) := by
  sorry

end QuadTori
