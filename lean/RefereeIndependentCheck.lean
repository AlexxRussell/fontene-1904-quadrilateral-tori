import Joint

namespace RefereeIndependentCheck

theorem frozen_target_binding : ((∀ p q : ℕ, 3 ≤ p → 3 ≤ q →
   (∃ (X : Grid.Ix p → Grid.Ix q → Grid.E) (H : Grid.Ix p → Grid.Ix q → Grid.Cov),
     Grid.Proper X H) ∧ (Grid.Regular p q ↔ ¬ (p = 3 ∧ q = 3))) ∧
(∀ (X : Grid.Ix 3 → Grid.Ix 3 → Grid.E) (H : Grid.Ix 3 → Grid.Ix 3 → Grid.Cov),
   Grid.Proper X H → ∀ a b c d, Grid.Equilibrium X H a b c d → a 0 0 = 0 →
   ∀ i j, a i j = 0 ∧ b i j = 0 ∧ c i j = 0 ∧ d i j = 0) ∧
(∀ {V F J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
   (S : Shape.Table V F J),
   ((∃ x, Shape.Realizes S x) ∧ ∀ x, Shape.Realizes S x → ¬ Shape.Legendre S x) ↔
     ((∃ s, Shape.guard S s ≠ 0) ∧ ∀ s, Shape.guard S s ≠ 0 →
       ∀ cols, Shape.minor S (Shape.generic S s) cols = 0)) ∧
(∀ {E R B : Type} (T : Transport.Routing E R) (M : (E → ℝ) →ₗ[ℝ] (B → ℝ)),
   Transport.transfers T M →
   Module.finrank ℝ (LinearMap.ker M) =
     Module.finrank ℝ (LinearMap.ker (M.comp (Transport.expand T)))) ∧
(∀ h A J t d : ℕ, A + J + 8 = 8*h + t → 2*t ≤ J → 4*d ≤ 3*J →
   1 ≤ h ∧ 2*A + J + 16 ≤ 16*h ∧ 5*A + 3*t + 4*d ≤ 72*(h-1) ∧
     (h = 1 → A = 0 ∧ t = 0 ∧ J = 0 ∧ d = 0))) ∧
((∀ {K : Type} [Field K] {p q : ℕ} [NeZero p] [NeZero q],
   3 ≤ p → 3 ≤ q → ¬ (p = 3 ∧ q = 3) →
   ∀ (P : Ideal (MvPolynomial (FlagMoves.Coord (GridBars.Node p q)) K)) [P.IsPrime],
   P ∈ ((FlagMoves.sys (@GridBars.B p q)).ideal K).minimalPrimes →
   FlagMoves.exactFlags GridBars.B (QuadraticSystem.System.generic P) →
   ∀ w : FlagMoves.Flag (@GridBars.B p q) → P.ResidueField,
   TwoTests.relation ((FlagMoves.sys GridBars.B).row (QuadraticSystem.System.generic P)) w →
     ∀ e, w e = 0) ∧
(∀ {V F J : Type} [Fintype V] [Fintype J] [DecidableEq J] (S : Shape.Table V F J),
   (PrimeLabels.labels (FaceAtlas.base (Shape.cell S))).Finite ∧
   (((∃ x, Shape.Realizes S x) ∧ ∀ x, Shape.Realizes S x → ¬ Shape.Legendre S x) ↔
    PrimeLabels.pattern (FaceAtlas.base (Shape.cell S)) (FaceAtlas.tests S)
      (FaceAtlas.regularPolys (Shape.cell S))))) ∧
((∀ {V F J : Type} [Fintype V] [Fintype J] [DecidableEq J]
     (S : Shape.Table V F J), MapGeometry.MapData S →
   (((∃ z, MapGeometry.B S z) ∧
     ∀ z, MapGeometry.B S z → (FaceRank.jacobian S z).rank < Fintype.card J) ↔
     Insertion.cover (FaceAtlas.base (Shape.cell S)) (FaceAtlas.tests S)
       (FaceAtlas.regularPolys (Shape.cell S)))) ∧
(∀ {V J : Type} [Fintype V] [Fintype J] [DecidableEq J] (D : J → Shape.Quad V),
   (PrimeLabels.labels (FaceAtlas.base D)).Finite ∧
   ∀ {W F : Type} [Fintype W] (S : Shape.Table (V ⊕ W) F J),
   AtlasFamily.extendsRows D S → MapGeometry.MapData S →
   (((∃ z, MapGeometry.B S z) ∧
     ∀ z, MapGeometry.B S z → (FaceRank.jacobian S z).rank < Fintype.card J) ↔
     Insertion.cover (FaceAtlas.base D) (Insertion.coefficients (AtlasFamily.checks S))
       (FaceAtlas.regularPolys D))) ∧
(∀ {V : Type} [DecidableEq V] (R : Peel.Rule V) (s : Finset V),
    ∃! t, R.reaches s t ∧ R.fixed t) ∧
(∀ {V : Type} [Fintype V] (S : V → CutCount.Star) (h g c J : ℕ),
   (∑ v, (S v).degree) + J + 8*c = 4 * Fintype.card V + 8*h →
   2 * (∑ v, (S v).marks) ≤ 3*J →
   (∑ v, (S v).earlier) + c = Fintype.card V →
   h ≤ g → 1 ≤ c → (∑ v, CutCount.cuts (S v)) ≤ 8*g - 7) ∧
(∀ {K X Y U C : Type} [Field K] [AddCommGroup X] [Module K X]
   [AddCommGroup Y] [Module K Y] [AddCommGroup U] [Module K U]
   [AddCommGroup C] [Module K C] [Module.Finite K C]
   (u : X →ₗ[K] U) (c : X →ₗ[K] C) (t : Y →ₗ[K] X),
   Function.Surjective u → LinearMap.range t = LinearMap.ker u →
   Module.finrank K ((U × C) ⧸ LinearMap.range (u.prod c)) +
     Module.finrank K (LinearMap.range (c.comp t)) = Module.finrank K C)) ∧
((∀ (p q : ℕ) [NeZero p] [NeZero q], 3 ≤ p → 3 ≤ q →
  (∃ x : AffineGrid.Positions p q, AffineGrid.Admissible x) ∧
  ((∃ x : AffineGrid.Positions p q, AffineGrid.Admissible x ∧
    (AffineGrid.jac x).rank = p*q) ↔ ¬ (p = 3 ∧ q = 3))) ∧
(∀ x : AffineGrid.Positions 3 3, AffineGrid.Admissible x →
  (AffineGrid.jac x).rank = 8) ∧
(∀ (p q : ℕ) [NeZero p] [NeZero q], 3 ≤ p → 3 ≤ q →
  ∀ x : AffineGrid.Positions p q, AffineGrid.Admissible x →
  ((AffineGrid.jac x).rank = p*q ↔ Grid.Free (AffineGrid.column x) (AffineGrid.face x))) ∧
(∀ (p q : ℕ) (x : AffineGrid.Positions p q) (f : AffineGrid.Index p q)
   (c : Shape.Coord (AffineGrid.Index p q)) (z : ℝ),
  Shape.vol (x + z • Shape.unitMove c) (AffineGrid.square f) =
    Shape.vol x (AffineGrid.square f) + z * AffineGrid.jac x f c +
    z^2 * Shape.diff (Shape.unitMove c) x (AffineGrid.square f) +
    z^3 * Shape.vol (Shape.unitMove c) (AffineGrid.square f))) ∧
(∀ {V J : Type} [Fintype V] [Fintype J] (D : J → Shape.Quad V),
  (∀ r : ℕ, (RankCatalogue.families D r).Finite) ∧
  (∀ r : ℕ, Fintype.card J < r → RankCatalogue.families D r = ∅) ∧
  ∀ {W F : Type} [Fintype W] (S : Shape.Table (V ⊕ W) F J),
  AtlasFamily.extendsRows D S → MapGeometry.MapData S →
    (∀ r : ℕ, (∃ z, MapGeometry.B S z ∧ (FaceRank.jacobian S z).rank = r) ↔
      ∃ A ∈ RankCatalogue.families D r, Disjoint A (OldTests.shown S)) ∧
    (((∃ z, MapGeometry.B S z) ∧
      ∀ z, MapGeometry.B S z → (FaceRank.jacobian S z).rank < Fintype.card J) ↔
     ((∃ r < Fintype.card J, ∃ A ∈ RankCatalogue.families D r,
         Disjoint A (OldTests.shown S)) ∧
       ∃ s : Finset (OldTests.Pattern V), ↑s ⊆ OldTests.shown S ∧
         s.card ≤ (RankCatalogue.families D (Fintype.card J)).ncard ∧
         ∀ A ∈ RankCatalogue.families D (Fintype.card J), ∃ i ∈ s, i ∈ A))) ∧
(∀ {K : Type} [Field K] {p q : ℕ} [NeZero p] [NeZero q],
  3 ≤ p → 3 ≤ q → ¬ (p = 3 ∧ q = 3) →
  ∀ (P : Ideal (MvPolynomial (Shape.Coord (GridBars.Node p q)) K)) [P.IsPrime],
  P ∈ (AffinePrime.equations p q K).minimalPrimes →
  AffinePrime.exactLocus (AffinePrime.genericPoint P) →
  (AffinePrime.jacobian (AffinePrime.genericPoint P)).rank = p*q) ∧
((∀ {E K : Type} [Fintype E] [Field K] [Infinite K] (W : Submodule K (E → K)),
  (∀ e, ∃ w ∈ W, w e ≠ 0) → ∃ w ∈ W, ∀ e, w e ≠ 0) ∧
(∀ {E V F T K : Type} [Fintype E] [Fintype V] [Fintype F] [Fintype T]
  [DecidableEq V] [DecidableEq F] [Field K] (v : E → V) (f : E → F)
  (X : V → Fin 4 → K) (Y : F → Fin 4 → K),
  Girth.enough v (Y ∘ f) 2 → Girth.enough f (X ∘ v) 3 →
  ∀ (l g h c : ℕ) (length : T → ℕ),
  12 ≤ l → 1 ≤ c → h ≤ g → 1 ≤ g →
  Fintype.card E + 2*c = Fintype.card V + Fintype.card F + 2*h + Fintype.card T →
  (∑ t, length t) = 2 * Fintype.card E → (∀ t, l ≤ length t) →
  (l-2) * Module.finrank K (Girth.stresses v f X Y) ≤ 2*l*(g-1))) :=
  LegendreMap.principal

end RefereeIndependentCheck

#print axioms RefereeIndependentCheck.frozen_target_binding
