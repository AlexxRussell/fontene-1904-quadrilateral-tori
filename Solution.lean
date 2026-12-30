module

public import TorusProofs

@[expose] public section

noncomputable section

namespace QuadTori

theorem rank_classification (p q : ℕ) [NeZero p] [NeZero q] (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (∃ x : AffineGrid.Positions p q, AffineGrid.Admissible x) ∧
      ((∃ x : AffineGrid.Positions p q, AffineGrid.Admissible x ∧ (AffineGrid.jac x).rank = p * q) ↔
        ¬ (p = 3 ∧ q = 3)) :=
  LegendreMap.principal.2.2.2.1.1 p q hp hq

theorem three_by_three_rank (x : AffineGrid.Positions 3 3) (hx : AffineGrid.Admissible x) :
    (AffineGrid.jac x).rank = 8 :=
  LegendreMap.principal.2.2.2.1.2.1 x hx

theorem incidence_classification (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (∃ (X : Grid.Ix p → Grid.Ix q → Grid.E) (H : Grid.Ix p → Grid.Ix q → Grid.Cov), Grid.Proper X H) ∧
      (Grid.Regular p q ↔ ¬ (p = 3 ∧ q = 3)) :=
  LegendreMap.principal.1.1 p q hp hq

theorem three_by_three_stress (X : Grid.Ix 3 → Grid.Ix 3 → Grid.E) (H : Grid.Ix 3 → Grid.Ix 3 → Grid.Cov)
    (hX : Grid.Proper X H) (a b c d : Grid.Ix 3 → Grid.Ix 3 → ℝ) (h : Grid.Equilibrium X H a b c d) (h0 : a 0 0 = 0) :
    ∀ i j, a i j = 0 ∧ b i j = 0 ∧ c i j = 0 ∧ d i j = 0 :=
  LegendreMap.principal.1.2.1 X H hX a b c d h h0

theorem component_rank {K : Type} [Field K] {p q : ℕ} [NeZero p] [NeZero q] (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hpq : ¬ (p = 3 ∧ q = 3)) (P : Ideal (MvPolynomial (Shape.Coord (GridBars.Node p q)) K)) [P.IsPrime]
    (hP : P ∈ (AffinePrime.equations p q K).minimalPrimes) (hx : AffinePrime.exactLocus (AffinePrime.genericPoint P)) :
    (AffinePrime.jacobian (AffinePrime.genericPoint P)).rank = p * q :=
  LegendreMap.principal.2.2.2.2.2.1 hp hq hpq P hP hx

theorem girth_stress_bound {E V F T K : Type} [Fintype E] [Fintype V] [Fintype F] [Fintype T]
    [DecidableEq V] [DecidableEq F] [Field K] (v : E → V) (f : E → F) (X : V → Fin 4 → K) (Y : F → Fin 4 → K)
    (hv : Girth.enough v (Y ∘ f) 2) (hf : Girth.enough f (X ∘ v) 3) (l g h c : ℕ) (length : T → ℕ)
    (hl : 12 ≤ l) (hc : 1 ≤ c) (hg : h ≤ g) (h1 : 1 ≤ g)
    (euler : Fintype.card E + 2 * c = Fintype.card V + Fintype.card F + 2 * h + Fintype.card T)
    (total : ∑ t, length t = 2 * Fintype.card E) (long : ∀ t, l ≤ length t) :
    (l - 2) * Module.finrank K (Girth.stresses v f X Y) ≤ 2 * l * (g - 1) :=
  LegendreMap.principal.2.2.2.2.2.2.2 v f X Y hv hf l g h c length hl hc hg h1 euler total long

end QuadTori

#print axioms QuadTori.rank_classification
#print axioms QuadTori.three_by_three_rank
#print axioms QuadTori.incidence_classification
#print axioms QuadTori.three_by_three_stress
#print axioms QuadTori.component_rank
#print axioms QuadTori.girth_stress_bound
