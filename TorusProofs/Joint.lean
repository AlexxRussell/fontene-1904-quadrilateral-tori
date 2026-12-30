module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Logic.Relation
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

@[expose] public section

section GridDefsScope
/-! Incidence differentials in homogeneous coordinates for a toroidal grid. -/
namespace Grid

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

def Regular (p q : ℕ) : Prop :=
  ∃ (X : Ix p → Ix q → E) (H : Ix p → Ix q → Cov), Proper X H ∧ Free X H

/-- The space of differences in the second polygon contains those of the first. -/
def Covers (u : Ix p → E) (v : Ix q → E) : Prop :=
  ∀ L : Cov, (∀ j, L (v (j+1) - v j) = 0) → ∀ i, L (u (i+1) - u i) = 0

end Grid
end GridDefsScope

section TransposeScope
namespace Grid
variable {p q : ℕ}
theorem transpose (h : Regular p q) : Regular q p := by
  obtain ⟨X,H,inc,free⟩ := h
  refine ⟨fun i j => X j i, fun i j => H j i, fun i j k l => (inc j i l k).trans and_comm, ?_⟩
  intro a b c d stress i j
  have e : Equilibrium X H (fun w z => a z w) (fun w z => c z w)
      (fun w z => b z w) (fun w z => d z w) := by
    constructor
    · intro w z
      rw [add_right_comm (a z w • X w z)]
      exact stress.1 z w
    · intro w z
      rw [add_right_comm (a z w • H w z)]
      exact stress.2 z w
  obtain ⟨ha,hc,hb,hd⟩ := free _ _ _ _ e j i
  exact ⟨ha,hb,hc,hd⟩
end Grid
end TransposeScope

section GridExistScope
namespace Grid
noncomputable section

private def label {n : ℕ} (i : Ix n) : ℝ := i.val

private lemma label_eq {n : ℕ} [NeZero n] (i k : Ix n) :
    label i = label k ↔ i = k := by
  simp only [label, Nat.cast_inj, (ZMod.val_injective n).eq_iff]

private def flat (x y : ℝ) : E := ![0, x, y, 0]

private def parabola (t a : ℝ) : E := flat (t * a) (-(t * a * (a + 1)))

private def cubic (b : ℝ) : E := ![1, b ^ 2, b ^ 3, b]

private def coord (r : Fin 4) : Cov :=
  LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) r

private def plane (t a a' b b' : ℝ) : Cov :=
  let m := a + a' + 1
  let s := m + b + b'
  (b * b' * s - t * a * a') • coord 0 + m • coord 1 + coord 2 +
    (b * b' - (b + b') * s) • coord 3

/-- The two summands have the two endpoints of their respective edges as roots. -/
private lemma plane_eval (t a a' b b' c d : ℝ) :
    plane t a a' b b' (parabola t c + cubic d) =
      (d - b) * (d - b') * (d + (a + a' + 1 + b + b')) -
        t * ((c - a) * (c - a')) := by
  simp [plane, coord, parabola, flat, cubic, smul_eq_mul]
  ring

/-- A single scale avoids cancellation for every pair of a face and a vertex. -/
private lemma choose_scale {I J : Type} [Finite I] [Finite J]
    (r : I → I → ℝ) (s : I → J → J → ℝ) :
    ∃ t : ℝ, ∀ i j k l, s i j l - t * r i k = 0 ↔ r i k = 0 ∧ s i j l = 0 := by
  let ratio : I × J × I × J → ℝ := fun (i, j, k, l) => s i j l / r i k
  obtain ⟨t, ht⟩ := (Set.finite_range ratio).exists_notMem
  refine ⟨t, fun i j k l => ?_⟩
  constructor
  · intro h
    have e := sub_eq_zero.mp h
    have hr : r i k = 0 := by
      by_contra hn
      exact ht ⟨(i, j, k, l), (div_eq_iff hn).mpr e⟩
    exact ⟨hr, by rw [e, hr, mul_zero]⟩
  · rintro ⟨hr, hs⟩
    rw [hs, hr, mul_zero, sub_zero]

private def edge (n : ℕ) : E := cubic ((n : ℝ) + 1) - cubic n

/-- The second differences of the cubic at 0 and 1 span the plane of the parabola. -/
private lemma flat_eq (x y : ℝ) :
    flat x y = (x - y / 6) • (edge 1 - edge 0) +
      (y / 6 - x / 2) • (edge 2 - edge 1) := by
  funext r
  fin_cases r <;> norm_num [flat, edge, cubic] <;> ring

private lemma cubic_covers {p q : ℕ} (hq : 4 ≤ q) (t : ℝ) :
    Covers (fun i : Ix p => parabola t (label i)) (fun j : Ix q => cubic (label j)) := by
  intro L h i
  have he (n : ℕ) (hn : n + 1 < q) : L (edge n) = 0 := by
    have hn' : n < q := by omega
    have e : L (cubic (label ((n : Ix q) + 1)) - cubic (label (n : Ix q))) = 0 :=
      h (n : Ix q)
    unfold label at e
    rw [← Nat.cast_succ, ZMod.val_natCast_of_lt (show n.succ < q from hn),
      ZMod.val_natCast_of_lt hn', Nat.cast_succ] at e
    exact e
  have hf (x y : ℝ) : L (flat x y) = 0 := by
    rw [flat_eq, map_add, map_smul, map_smul, map_sub, map_sub,
      he 0 (by omega), he 1 (by omega), he 2 (by omega)]
    simp
  unfold parabola
  rw [map_sub, hf, hf, sub_zero]

theorem standard_grid_exists (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    ∃ (u : Ix p → E) (v : Ix q → E) (H : Ix p → Ix q → Cov),
      Proper (fun i j => u i + v j) H ∧ (4 ≤ q → Covers u v) := by
  let : NeZero p := ⟨by omega⟩
  let : NeZero q := ⟨by omega⟩
  let r (i k : Ix p) := (label k - label i) * (label k - label (i + 1))
  let s (i : Ix p) (j l : Ix q) :=
    (label l - label j) * (label l - label (j + 1)) *
      (label l + (label i + label (i + 1) + 1 + label j + label (j + 1)))
  obtain ⟨t, ht⟩ := choose_scale r s
  refine ⟨fun i => parabola t (label i), fun j => cubic (label j),
    fun i j => plane t (label i) (label (i + 1)) (label j) (label (j + 1)),
    ?_, fun h => cubic_covers h t⟩
  intro i j k l
  rw [plane_eval]
  refine (ht i j k l).trans ?_
  have hpos : label l + (label i + label (i + 1) + 1 + label j + label (j + 1)) ≠ 0 := by
    unfold label
    positivity
  simp only [r, s, mul_eq_zero, hpos, or_false, sub_eq_zero, label_eq]

theorem additive_exists (p q : ℕ) (hp : 3 ≤ p) (hq : 4 ≤ q) :
    ∃ (u : Ix p → E) (v : Ix q → E) (H : Ix p → Ix q → Cov),
      Proper (fun i j => u i + v j) H ∧ Covers u v := by
  obtain ⟨u,v,H,inc,cov⟩ := standard_grid_exists p q hp (by omega)
  exact ⟨u,v,H,inc,cov hq⟩

theorem realized (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    ∃ (X : Ix p → Ix q → E) (H : Ix p → Ix q → Cov), Proper X H := by
  obtain ⟨u,v,H,inc,_⟩ := standard_grid_exists p q hp hq
  exact ⟨_, H, inc⟩
end
end Grid
end GridExistScope

section AdditiveScope
namespace Grid
variable {p q : ℕ}

private lemma near_distinct (h : 3 ≤ p) (i : Ix p) :
    i - 1 ≠ i ∧ i - 1 ≠ i+1 ∧ i+1 ≠ i := by
  have h1 : (1 : Ix p) ≠ 0 := by
    have one := ZMod.val_natCast_of_lt (n := p) (a := 1) (by omega)
    have zero := ZMod.val_natCast_of_lt (n := p) (a := 0) (by omega)
    simp only [Nat.cast_one] at one
    simp only [Nat.cast_zero] at zero
    intro eq
    rw [eq, zero] at one
    omega
  have h2 : (1 : Ix p) + 1 ≠ 0 := by
    have two := ZMod.val_natCast_of_lt (n := p) (a := 2) (by omega)
    have zero := ZMod.val_natCast_of_lt (n := p) (a := 0) (by omega)
    simp only [Nat.cast_zero] at zero
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one] at two
    intro eq
    rw [eq, zero] at two
    omega
  refine ⟨fun eq => h1 ?_, fun eq => h2 ?_, fun eq => h1 ?_⟩
  · exact (sub_eq_self.mp eq)
  · have h' := sub_eq_iff_eq_add.mp eq
    rw [add_assoc] at h'
    exact add_left_cancel (h'.symm.trans (add_zero i).symm)
  · exact add_left_cancel (eq.trans (add_zero i).symm)

private lemma cycle {α : Type*} (h : 0 < p) (f : Ix p → α)
    (step : ∀ i, f i = f (i-1)) (s t : Ix p) : f s = f t := by
  have : NeZero p := ⟨Nat.ne_of_gt h⟩
  have hn (n : ℕ) : f (n : Ix p) = f 0 := by
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih =>
      rw [Nat.cast_succ, step ((n : Ix p) + 1), add_sub_cancel_right, ih]
  simpa only [ZMod.natCast_zmod_val] using (hn s.val).trans (hn t.val).symm

private lemma coefficients (hp : 3 ≤ p) (hq : 3 ≤ q)
    (u : Ix p → E) (v : Ix q → E) (H : Ix p → Ix q → Cov)
    (inc : Proper (fun i j => u i + v j) H) (i : Ix p) (j : Ix q) (a b c d : ℝ)
    (rel : a • (u i + v j) + b • (u (i+1) + v j) +
      c • (u i + v (j+1)) + d • (u (i+1) + v (j+1)) = 0) :
    b = -a ∧ c = -a ∧ d = a := by
  obtain ⟨_, lr, r⟩ := near_distinct hp i
  obtain ⟨_, tb, w⟩ := near_distinct hq j
  have eq : (a-d) • (u i + v j) + (b+d) • (u (i+1) + v j) +
      (c+d) • (u i + v (j+1)) = 0 := by
    rw [← rel]
    module
  have hb : b+d = 0 := by
    have g := congrArg (H (i-1) j) eq
    have h0 := (inc (i-1) j i j).mpr ⟨.inr (sub_add_cancel i 1).symm, .inl rfl⟩
    have h1 := (inc (i-1) j i (j+1)).mpr ⟨.inr (sub_add_cancel i 1).symm, .inr rfl⟩
    have h2 : H (i-1) j (u (i+1) + v j) ≠ 0 := by
      rw [Ne, inc (i-1) j (i+1) j, sub_add_cancel]
      exact fun h => h.1.elim lr.symm r
    simp only [map_add, map_smul, map_zero, smul_eq_mul] at g h0 h1 h2
    rw [h0, h1] at g
    simpa [h2] using g
  have hc : c+d = 0 := by
    have g := congrArg (H i (j-1)) eq
    have h0 := (inc i (j-1) i j).mpr ⟨.inl rfl, .inr (sub_add_cancel j 1).symm⟩
    have h1 := (inc i (j-1) (i+1) j).mpr ⟨.inr rfl, .inr (sub_add_cancel j 1).symm⟩
    have h2 : H i (j-1) (u i + v (j+1)) ≠ 0 := by
      rw [Ne, inc i (j-1) i (j+1), sub_add_cancel]
      exact fun h => h.2.elim tb.symm w
    simp only [map_add, map_smul, map_zero, smul_eq_mul] at g h0 h1 h2
    rw [h0, h1] at g
    simpa [h2] using g
  have ha : a-d = 0 := by
    rw [hb, hc, zero_smul, zero_smul, add_zero, add_zero] at eq
    apply (smul_eq_zero.mp eq).resolve_right
    intro h
    have hl : H (i+1) j (u i + v j) = 0 := by rw [h, map_zero]
    have h' := ((inc (i+1) j i j).mp hl).1
    rcases h' with e | e
    · exact r e.symm
    · apply lr
      rw [sub_eq_iff_eq_add]
      exact e
  exact ⟨by linear_combination hb + ha, by linear_combination hc + ha, (sub_eq_zero.mp ha).symm⟩

theorem additive_free (hp : 3 ≤ p) (hq : 3 ≤ q)
    (u : Ix p → E) (v : Ix q → E) (H : Ix p → Ix q → Cov)
    (inc : Proper (fun i j => u i + v j) H) (cov : Covers u v) :
    Free (fun i j => u i + v j) H := by
  intro a b c d stress
  have coeff (i : Ix p) (j : Ix q) := coefficients hp hq u v H inc i j
    (a i j) (b i j) (c i j) (d i j) (stress.1 i j)
  let C (i : Ix p) (j : Ix q) : Cov := a i j • H i j
  have hit (i : Ix p) (j : Ix q) (k : Ix p) (l : Ix q)
      (h : (k = i ∨ k = i+1) ∧ (l = j ∨ l = j+1)) :
      C i j (u k + v l) = 0 := by
    change a i j • H i j (u k + v l) = 0
    rw [(inc i j k l).mpr h, smul_zero]
  have du (i : Ix p) (j : Ix q) : C i j (u (i+1) - u i) = 0 := by
    rw [← add_sub_add_right_eq_sub (u (i+1)) (u i) (v j), map_sub,
      hit i j (i+1) j ⟨.inr rfl,.inl rfl⟩, hit i j i j ⟨.inl rfl,.inl rfl⟩, sub_self]
  have dv (i : Ix p) (j : Ix q) : C i j (v (j+1) - v j) = 0 := by
    rw [show v (j+1) - v j = (u i + v (j+1)) - (u i + v j) by abel, map_sub,
      hit i j i (j+1) ⟨.inl rfl,.inr rfl⟩, hit i j i j ⟨.inl rfl,.inl rfl⟩, sub_self]
  have fixed (i : Ix p) (j l : Ix q) : C i j - C (i-1) j = C i l - C (i-1) l := by
    refine cycle (p := q) (by omega) (fun k => C i k - C (i-1) k) ?_ j l
    intro k
    have h := stress.2 i k
    rw [(coeff (i-1) k).1, (coeff i (k-1)).2.1, (coeff (i-1) (k-1)).2.2] at h
    dsimp only [C]
    rw [← sub_eq_zero]
    convert h using 1
    module
  have allDu (i : Ix p) (j : Ix q) (k : Ix p) : C i j (u (k+1)-u k) = 0 := by
    refine Eq.trans (cycle (p := p) (by omega) (fun x => C x j (u (k+1)-u k)) ?_ i k) (du k j)
    intro x
    apply sub_eq_zero.mp
    refine cov (C x j - C (x-1) j) ?_ k
    intro l
    rw [fixed x j l, LinearMap.sub_apply, dv, dv, sub_self]
  intro i j
  have zero : a i j = 0 := by
    have he := allDu i j (i-1)
    rw [sub_add_cancel, map_sub] at he
    have hn := hit i j i j ⟨.inl rfl,.inl rfl⟩
    rw [map_add] at hn
    have hz : C i j (u (i-1) + v j) = 0 := by rw [map_add, ← sub_eq_zero.mp he, hn]
    change a i j * H i j (u (i-1) + v j) = 0 at hz
    apply (mul_eq_zero.mp hz).resolve_right
    intro h
    obtain ⟨hl,hlr,_⟩ := near_distinct hp i
    exact ((inc i j (i-1) j).mp h).1.elim hl hlr
  obtain ⟨x,y,z⟩ := coeff i j
  exact ⟨zero, by rw [x,zero,neg_zero], by rw [y,zero,neg_zero], z.trans zero⟩

end Grid
end AdditiveScope

section FonteneScope
/-! Every proper 3 by 3 configuration carries a nonzero stress. -/
namespace Grid
namespace FonteneAux

open Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The incidence pattern over an arbitrary real vector space. -/
private def Inc (X : ZMod 3 → ZMod 3 → V) (H : ZMod 3 → ZMod 3 → Dual ℝ V) : Prop :=
  ∀ i j k l, H i j (X k l) = 0 ↔ (k = i ∨ k = i+1) ∧ (l = j ∨ l = j+1)

private lemma on {X : ZMod 3 → ZMod 3 → V} {H : ZMod 3 → ZMod 3 → Dual ℝ V}
    (hp : Inc X H) {i j k l : ZMod 3} (h : (k = i ∨ k = i+1) ∧ (l = j ∨ l = j+1)) :
    H i j (X k l) = 0 := (hp i j k l).2 h

private lemma off {X : ZMod 3 → ZMod 3 → V} {H : ZMod 3 → ZMod 3 → Dual ℝ V}
    (hp : Inc X H) {i j k l : ZMod 3} (h : ¬ ((k = i ∨ k = i+1) ∧ (l = j ∨ l = j+1))) :
    H i j (X k l) ≠ 0 := fun h0 => h ((hp i j k l).1 h0)

private lemma z01 : (0 : ZMod 3) + 1 = 1 := by decide
private lemma z11 : (1 : ZMod 3) + 1 = 2 := by decide
private lemma z21 : (2 : ZMod 3) + 1 = 0 := by decide

private lemma cases3 {P : ZMod 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : ZMod 3) : P i := by
  have h : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases h i with h | h | h
  · rw [h]; exact h0
  · rw [h]; exact h1
  · rw [h]; exact h2

private lemma dep4 (hV : finrank ℝ V = 4) (L : Dual ℝ V) (hL : L ≠ 0) (a b c d : V)
    (ha : L a = 0) (hb : L b = 0) (hc : L c = 0) (hd : L d = 0) :
    ∃ x y z t : ℝ, x • a + y • b + z • c + t • d = 0 ∧
      ¬ (x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0) := by
  have hdep : ¬ LinearIndependent ℝ ![a, b, c, d] := by
    intro hli
    have hs := hli.span_eq_top_of_card_eq_finrank (by simp [hV])
    apply hL
    have hle : Submodule.span ℝ (Set.range ![a, b, c, d]) ≤ LinearMap.ker L := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      fin_cases n
      · exact LinearMap.mem_ker.2 ha
      · exact LinearMap.mem_ker.2 hb
      · exact LinearMap.mem_ker.2 hc
      · exact LinearMap.mem_ker.2 hd
    rw [hs] at hle
    refine LinearMap.ext fun v => ?_
    exact LinearMap.mem_ker.1 (hle (Submodule.mem_top (x := v)))
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨g, hg, n, hn⟩ := hdep
  refine ⟨g 0, g 1, g 2, g 3, ?_, ?_⟩
  · simpa [Fin.sum_univ_four] using hg
  · rintro ⟨h0, h1, h2, h3⟩
    apply hn
    fin_cases n
    · exact h0
    · exact h1
    · exact h2
    · exact h3

private lemma cov3 (hV : finrank ℝ V = 4) (v : ZMod 3 → V) :
    ∃ L : Dual ℝ V, L ≠ 0 ∧ ∀ i, L (v i) = 0 := by
  have hlt : Submodule.span ℝ (Set.range v) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    have h1 : finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ Fintype.card (ZMod 3) :=
      finrank_range_le_card v
    rw [h, finrank_top, hV, ZMod.card] at h1
    omega
  obtain ⟨L, hL, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  exact ⟨L, hL, fun i => LinearMap.mem_ker.1 (hle (Submodule.subset_span ⟨i, rfl⟩))⟩

/-- Ratio along an edge in the first direction. -/
private noncomputable def r (X : ZMod 3 → ZMod 3 → V) (H : ZMod 3 → ZMod 3 → Dual ℝ V)
    (i j : ZMod 3) : ℝ := H i (j+1) (X i j) / H i (j+1) (X (i+1) j)

/-- Ratio along an edge in the second direction. -/
private noncomputable def s (X : ZMod 3 → ZMod 3 → V) (H : ZMod 3 → ZMod 3 → Dual ℝ V)
    (i j : ZMod 3) : ℝ := H (i+1) j (X i j) / H (i+1) j (X i (j+1))

private lemma r_ne {X : ZMod 3 → ZMod 3 → V} {H : ZMod 3 → ZMod 3 → Dual ℝ V}
    (hp : Inc X H) (i j : ZMod 3) : r X H i j ≠ 0 :=
  div_ne_zero (off hp (by revert i j; decide)) (off hp (by revert i j; decide))

private lemma s_ne {X : ZMod 3 → ZMod 3 → V} {H : ZMod 3 → ZMod 3 → Dual ℝ V}
    (hp : Inc X H) (i j : ZMod 3) : s X H i j ≠ 0 :=
  div_ne_zero (off hp (by revert i j; decide)) (off hp (by revert i j; decide))

private lemma H_ne {X : ZMod 3 → ZMod 3 → V} {H : ZMod 3 → ZMod 3 → Dual ℝ V}
    (hp : Inc X H) (i j : ZMod 3) : H i j ≠ 0 := by
  have h1 : H i j (X (i+1+1) j) ≠ 0 := off hp (by revert i j; decide)
  intro h
  exact h1 (by simp [h])

private lemma ratio {x y p q : ℝ} (hq : q ≠ 0) (h : x * p + y * q = 0) : y = -(x * (p / q)) := by
  rw [← mul_div_assoc, ← neg_div, eq_div_iff hq]
  linarith

/-- The normalized relation among the four corners of a face, together with
the agreement of the two ways of reaching the opposite corner. -/
private lemma face (hV : finrank ℝ V = 4)
    {X : ZMod 3 → ZMod 3 → V} {H : ZMod 3 → ZMod 3 → Dual ℝ V}
    (hp : Inc X H) (i j : ZMod 3) :
    X i j - r X H i j • X (i+1) j - s X H i j • X i (j+1)
        + (s X H i j * r X H i (j+1)) • X (i+1) (j+1) = 0 ∧
      s X H i j * r X H i (j+1) = r X H i j * s X H (i+1) j := by
  -- incidences of the opposite plane for each of the four edges of the face
  have a1 : ∀ i j, H i (j+1) (X i (j+1)) = 0 := fun i j => on hp (by revert i j; decide)
  have a2 : ∀ i j, H i (j+1) (X (i+1) (j+1)) = 0 := fun i j => on hp (by revert i j; decide)
  have b1 : ∀ i j, H (i+1) j (X (i+1) j) = 0 := fun i j => on hp (by revert i j; decide)
  have b2 : ∀ i j, H (i+1) j (X (i+1) (j+1)) = 0 := fun i j => on hp (by revert i j; decide)
  have c1 : ∀ i j, H i (j+1+1) (X i j) = 0 := fun i j => on hp (by revert i j; decide)
  have c2 : ∀ i j, H i (j+1+1) (X (i+1) j) = 0 := fun i j => on hp (by revert i j; decide)
  have d1 : ∀ i j, H (i+1+1) j (X i j) = 0 := fun i j => on hp (by revert i j; decide)
  have d2 : ∀ i j, H (i+1+1) j (X i (j+1)) = 0 := fun i j => on hp (by revert i j; decide)
  have n1 : ∀ i j, H i (j+1) (X (i+1) j) ≠ 0 := fun i j => off hp (by revert i j; decide)
  have n2 : ∀ i j, H (i+1) j (X i (j+1)) ≠ 0 := fun i j => off hp (by revert i j; decide)
  have n3 : ∀ i j, H i (j+1+1) (X (i+1) (j+1)) ≠ 0 :=
    fun i j => off hp (by revert i j; decide)
  have n4 : ∀ i j, H (i+1+1) j (X (i+1) (j+1)) ≠ 0 :=
    fun i j => off hp (by revert i j; decide)
  obtain ⟨x, y, z, t, hrel, hnz⟩ := dep4 hV (H i j) (H_ne hp i j)
    (X i j) (X (i+1) j) (X i (j+1)) (X (i+1) (j+1))
    (on hp ⟨Or.inl rfl, Or.inl rfl⟩) (on hp ⟨Or.inr rfl, Or.inl rfl⟩)
    (on hp ⟨Or.inl rfl, Or.inr rfl⟩) (on hp ⟨Or.inr rfl, Or.inr rfl⟩)
  have e1 := congrArg (H i (j+1)) hrel
  have e2 := congrArg (H (i+1) j) hrel
  have e3 := congrArg (H i (j+1+1)) hrel
  have e4 := congrArg (H (i+1+1) j) hrel
  simp only [map_add, map_smul, smul_eq_mul, map_zero, a1, a2, mul_zero, add_zero] at e1
  simp only [map_add, map_smul, smul_eq_mul, map_zero, b1, b2, mul_zero, add_zero] at e2
  simp only [map_add, map_smul, smul_eq_mul, map_zero, c1, c2, mul_zero, zero_add] at e3
  simp only [map_add, map_smul, smul_eq_mul, map_zero, d1, d2, mul_zero, zero_add, add_zero] at e4
  have hy : y = -(x * r X H i j) := ratio (n1 i j) e1
  have hz : z = -(x * s X H i j) := ratio (n2 i j) e2
  have ht : t = -(z * r X H i (j+1)) := ratio (n3 i j) e3
  have ht' : t = -(y * s X H (i+1) j) := ratio (n4 i j) e4
  have hx : x ≠ 0 := by
    intro h0
    apply hnz
    have y0 : y = 0 := by rw [hy, h0]; ring
    have z0 : z = 0 := by rw [hz, h0]; ring
    exact ⟨h0, y0, z0, by rw [ht, z0]; ring⟩
  constructor
  · have h : x • (X i j - r X H i j • X (i+1) j - s X H i j • X i (j+1)
        + (s X H i j * r X H i (j+1)) • X (i+1) (j+1)) = 0 := by
      refine Eq.trans ?_ hrel
      rw [ht, hz, hy]
      module
    exact (smul_eq_zero.1 h).resolve_left hx
  · apply mul_left_cancel₀ hx
    rw [hz] at ht
    rw [hy] at ht'
    linear_combination ht' - ht

/-- The ratios around a closed line in the first direction multiply to one. -/
private lemma row (hV : finrank ℝ V = 4)
    {X : ZMod 3 → ZMod 3 → V} {H : ZMod 3 → ZMod 3 → Dual ℝ V}
    (hp : Inc X H) (j : ZMod 3) : r X H 0 j * r X H 1 j * r X H 2 j = 1 := by
  have a1 : ∀ j, H 0 j (X 0 j) = 0 := fun j => on hp (by revert j; decide)
  have a2 : ∀ j, H 0 j (X 1 j) = 0 := fun j => on hp (by revert j; decide)
  have a3 : ∀ j, H 0 j (X 0 (j+1)) = 0 := fun j => on hp (by revert j; decide)
  have a4 : ∀ j, H 0 j (X 2 (j+1)) ≠ 0 := fun j => off hp (by revert j; decide)
  have b1 : ∀ j, H 2 j (X 0 j) = 0 := fun j => on hp (by revert j; decide)
  have b2 : ∀ j, H 2 j (X 1 j) ≠ 0 := fun j => off hp (by revert j; decide)
  have b3 : ∀ j, H 2 j (X 0 (j+1)) = 0 := fun j => on hp (by revert j; decide)
  have c1 : ∀ j, H 0 (j+1) (X 0 j) ≠ 0 := fun j => off hp (by revert j; decide)
  have c3 : ∀ j, H 0 (j+1) (X 0 (j+1)) = 0 := fun j => on hp (by revert j; decide)
  have d3 : ∀ j, H 1 j (X 0 (j+1)) ≠ 0 := fun j => off hp (by revert j; decide)
  obtain ⟨L, hL, hv'⟩ := cov3 hV (fun i => X i (j+1))
  have hv : ∀ i, L (X i (j+1)) = 0 := hv'
  have step : ∀ i, L (X i j) = r X H i j * L (X (i+1) j) := by
    intro i
    have h := congrArg L (face hV hp i j).1
    simp only [map_add, map_sub, map_smul, smul_eq_mul, map_zero, hv, mul_zero, add_zero,
      sub_zero] at h
    linarith
  have h0 : L (X 0 j) = r X H 0 j * L (X 1 j) := by simpa only [z01] using step 0
  have h1 : L (X 1 j) = r X H 1 j * L (X 2 j) := by simpa only [z11] using step 1
  have h2 : L (X 2 j) = r X H 2 j * L (X 0 j) := by simpa only [z21] using step 2
  have hne : L (X 0 j) ≠ 0 := by
    intro hz
    have h2z : L (X 2 j) = 0 := by rw [h2, hz, mul_zero]
    have h1z : L (X 1 j) = 0 := by rw [h1, h2z, mul_zero]
    obtain ⟨x, y, z, t, hrel, hnz⟩ := dep4 hV L hL (X 0 j) (X 1 j) (X 0 (j+1)) (X 2 (j+1))
      hz h1z (hv 0) (hv 2)
    apply hnz
    -- the face plane (0,j) isolates the last point
    have e1 := congrArg (H 0 j) hrel
    simp only [map_add, map_smul, smul_eq_mul, map_zero, a1, a2, a3, mul_zero, zero_add] at e1
    have t0 : t = 0 := (mul_eq_zero.1 e1).resolve_right (a4 j)
    -- the plane (2,j) then isolates the second point
    have e2 := congrArg (H 2 j) hrel
    simp only [map_add, map_smul, smul_eq_mul, map_zero, b1, b3, t0, mul_zero, zero_mul,
      zero_add, add_zero] at e2
    have y0 : y = 0 := (mul_eq_zero.1 e2).resolve_right (b2 j)
    -- the plane (0,j+1) isolates the first point
    have e3 := congrArg (H 0 (j+1)) hrel
    simp only [map_add, map_smul, smul_eq_mul, map_zero, c3, t0, y0, mul_zero, zero_mul,
      add_zero] at e3
    have x0 : x = 0 := (mul_eq_zero.1 e3).resolve_right (c1 j)
    -- finally a plane missing the remaining point
    have e4 := congrArg (H 1 j) hrel
    simp only [map_add, map_smul, smul_eq_mul, map_zero, t0, y0, x0, zero_mul,
      add_zero, zero_add] at e4
    exact ⟨x0, y0, (mul_eq_zero.1 e4).resolve_right (d3 j), t0⟩
  apply mul_right_cancel₀ hne
  linear_combination (-1 : ℝ) * h0 - r X H 0 j * h1 - r X H 0 j * r X H 1 j * h2

/-- The same statement in the second direction, by exchanging the two indices. -/
private lemma col (hV : finrank ℝ V = 4)
    {X : ZMod 3 → ZMod 3 → V} {H : ZMod 3 → ZMod 3 → Dual ℝ V}
    (hp : Inc X H) (i : ZMod 3) : s X H i 0 * s X H i 1 * s X H i 2 = 1 := by
  have hp' : Inc (fun a b => X b a) (fun a b => H b a) :=
    fun a b k l => (hp b a l k).trans and_comm
  exact row hV hp' i

/-- A multiplicative cocycle on the 3 by 3 torus with trivial periods integrates. -/
private lemma integrate (r s : ZMod 3 → ZMod 3 → ℝ)
    (hr : ∀ i j, r i j ≠ 0) (hs : ∀ i j, s i j ≠ 0)
    (hsq : ∀ i j, s i j * r i (j+1) = r i j * s (i+1) j)
    (hrow : r 0 0 * r 1 0 * r 2 0 = 1)
    (hcol : ∀ i, s i 0 * s i 1 * s i 2 = 1) :
    ∃ A : ZMod 3 → ZMod 3 → ℝ, (∀ i j, A i j ≠ 0) ∧
      (∀ i j, A (i+1) j = A i j * r i j) ∧ (∀ i j, A i (j+1) = A i j * s i j) := by
  have pick : ∀ a b c : ℝ, ∃ f : ZMod 3 → ℝ, f 0 = a ∧ f 1 = b ∧ f 2 = c := by
    intro a b c
    refine ⟨fun i => if i = 0 then a else if i = 1 then b else c, ?_, ?_, ?_⟩
    · exact if_pos rfl
    · exact (if_neg (by decide)).trans (if_pos rfl)
    · exact (if_neg (by decide)).trans (if_neg (by decide))
  obtain ⟨R, R0, R1, R2⟩ := pick 1 (r 0 0) (r 0 0 * r 1 0)
  choose S S0 S1 S2 using fun i => pick 1 (s i 0) (s i 0 * s i 1)
  have hRne : ∀ i, R i ≠ 0 := by
    refine cases3 ?_ ?_ ?_
    · rw [R0]; exact one_ne_zero
    · rw [R1]; exact hr _ _
    · rw [R2]; exact mul_ne_zero (hr _ _) (hr _ _)
  have hSne : ∀ i j, S i j ≠ 0 := by
    intro i
    refine cases3 ?_ ?_ ?_
    · rw [S0]; exact one_ne_zero
    · rw [S1]; exact hs _ _
    · rw [S2]; exact mul_ne_zero (hs _ _) (hs _ _)
  have hRstep : ∀ i, R (i+1) = R i * r i 0 := by
    refine cases3 ?_ ?_ ?_
    · rw [z01, R0, R1, one_mul]
    · rw [z11, R1, R2]
    · rw [z21, R0, R2, hrow]
  have hSstep : ∀ i j, S i (j+1) = S i j * s i j := by
    intro i
    refine cases3 ?_ ?_ ?_
    · rw [z01, S0, S1, one_mul]
    · rw [z11, S1, S2]
    · rw [z21, S0, S2, hcol]
  have q0 : ∀ i, s i 0 * r i 1 = r i 0 * s (i+1) 0 := by
    intro i
    have h := hsq i 0
    rwa [z01] at h
  have q1 : ∀ i, s i 1 * r i 2 = r i 1 * s (i+1) 1 := by
    intro i
    have h := hsq i 1
    rwa [z11] at h
  have hcross : ∀ i j, r i 0 * S (i+1) j = S i j * r i j := by
    intro i
    refine cases3 ?_ ?_ ?_
    · rw [S0, S0]; ring
    · rw [S1, S1]
      linear_combination -q0 i
    · rw [S2, S2]
      linear_combination (-(s (i+1) 1)) * q0 i - s i 0 * q1 i
  refine ⟨fun i j => R i * S i j, fun i j => mul_ne_zero (hRne i) (hSne i j), ?_, ?_⟩
  · intro i j
    change R (i+1) * S (i+1) j = R i * S i j * r i j
    rw [hRstep]
    linear_combination R i * hcross i j
  · intro i j
    change R i * S i (j+1) = R i * S i j * s i j
    rw [hSstep]
    ring

/-- Global nonzero weights turning every face into a signed parallelogram. -/
private lemma normalize (hV : finrank ℝ V = 4)
    {X : ZMod 3 → ZMod 3 → V} {H : ZMod 3 → ZMod 3 → Dual ℝ V} (hp : Inc X H) :
    ∃ A : ZMod 3 → ZMod 3 → ℝ, (∀ i j, A i j ≠ 0) ∧
      ∀ i j, A i j • X i j - A (i+1) j • X (i+1) j - A i (j+1) • X i (j+1)
        + A (i+1) (j+1) • X (i+1) (j+1) = 0 := by
  obtain ⟨A, hA, hAr, hAs⟩ := integrate (r X H) (s X H) (r_ne hp) (s_ne hp)
    (fun i j => (face hV hp i j).2) (row hV hp 0) (col hV hp)
  refine ⟨A, hA, fun i j => ?_⟩
  refine Eq.trans ?_ ((congrArg (fun v => A i j • v) (face hV hp i j).1).trans (smul_zero _))
  rw [hAr i (j+1), hAr i j, hAs i j]
  module

end FonteneAux

open FonteneAux in
/-- Every proper 3 by 3 configuration has a nonzero stress. -/
theorem fontene : ¬ Regular 3 3 := by
  rintro ⟨X, H, hp, hf⟩
  have hE : Module.finrank ℝ E = 4 := Module.finrank_fin_fun ℝ
  have hC : Module.finrank ℝ Cov = 4 := (Subspace.dual_finrank_eq (K := ℝ) (V := E)).trans hE
  obtain ⟨A, hA, hAX⟩ := normalize hE (X := X) (H := H) hp
  -- incidence is self-dual after negating both indices
  have hd : Inc (V := Cov) (fun i j => H (-i) (-j))
      (fun i j => Module.Dual.eval ℝ E (X (-i) (-j))) := by
    intro i j k l
    have e : ∀ m n : ZMod 3, (-m = -n ∨ -m = -n+1) ↔ (n = m ∨ n = m+1) := by decide
    exact (hp (-k) (-l) (-i) (-j)).trans (and_congr (e i k) (e j l))
  obtain ⟨B, hB, hBH⟩ := normalize hC hd
  have key : ∀ i j : ZMod 3, B (-i) (-j) • H i j - B (-(i-1)) (-j) • H (i-1) j
      - B (-i) (-(j-1)) • H i (j-1) + B (-(i-1)) (-(j-1)) • H (i-1) (j-1) = 0 := by
    intro i j
    have h := hBH (-i) (-j)
    have e1 : ∀ m : ZMod 3, -(-m+1) = m-1 := by decide
    have e2 : ∀ m : ZMod 3, -(m-1) = -m+1 := by decide
    simp only [neg_neg, e1] at h
    rw [e2 i, e2 j]
    exact h
  have heq : Equilibrium X H (fun i j => B (-i) (-j) * A i j)
      (fun i j => -(B (-i) (-j) * A (i+1) j)) (fun i j => -(B (-i) (-j) * A i (j+1)))
      (fun i j => B (-i) (-j) * A (i+1) (j+1)) := by
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · refine Eq.trans ?_
        ((congrArg (fun v => B (-i) (-j) • v) (hAX i j)).trans (smul_zero _))
      beta_reduce
      module
    · refine Eq.trans ?_ ((congrArg (fun v => A i j • v) (key i j)).trans (smul_zero _))
      beta_reduce
      rw [sub_add_cancel i 1, sub_add_cancel j 1]
      module
  exact mul_ne_zero (hB _ _) (hA _ _) (hf _ _ _ _ heq 0 0).1

end Grid
end FonteneScope

section GridFinishScope
namespace Grid
theorem wide (p q : ℕ) (hp : 3 ≤ p) (hq : 4 ≤ q) : Regular p q := by
  obtain ⟨u, v, H, inc, cov⟩ := additive_exists p q hp hq
  exact ⟨_, H, inc, additive_free hp (by omega) u v H inc cov⟩

theorem classify (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    Regular p q ↔ ¬ (p = 3 ∧ q = 3) := by
  constructor
  · rintro h ⟨rfl,rfl⟩
    exact fontene h
  · intro h
    rcases show 4 ≤ p ∨ 4 ≤ q by omega with a | a
    · exact transpose (wide q p hq a)
    · exact wide p q hp a
end Grid
end GridFinishScope

section RankEightScope
namespace Grid
private lemma iterateThree (P : Ix 3 → Prop) (h0 : P 0)
    (hs : ∀ i, P i → P (i+1)) (i : Ix 3) : P i := by
  have hn : ∀ n : ℕ, P (n : Ix 3) := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.cast_succ]; exact hs _ ih
  simpa only [ZMod.natCast_zmod_val] using hn i.val

/-- Removing the (0,0) flag of the face at (0,0) leaves independent
incidence equations. Paired with existence of a stress this gives
defect one, or rank eight after eliminating the planes. -/
theorem drop_one (X : Ix 3 → Ix 3 → E) (H : Ix 3 → Ix 3 → Cov)
    (inc : Proper X H) (a b c d : Ix 3 → Ix 3 → ℝ)
    (eq : Equilibrium X H a b c d) (start : a 0 0 = 0) :
    ∀ i j, a i j = 0 ∧ b i j = 0 ∧ c i j = 0 ∧ d i j = 0 := by
  have yes {i j k l} (h : (k = i ∨ k = i+1) ∧ (l = j ∨ l = j+1)) :
      H i j (X k l) = 0 := (inc i j k l).mpr h
  have no {i j k l} (h : ¬ ((k = i ∨ k = i+1) ∧ (l = j ∨ l = j+1))) :
      H i j (X k l) ≠ 0 := mt (inc i j k l).mp h
  have boundary1 : ∀ i j, H i (j+1) (X i (j+1)) = 0 := fun i j => yes (by revert i j; decide)
  have boundary2 : ∀ i j, H i (j+1) (X (i+1) (j+1)) = 0 := fun i j => yes (by revert i j; decide)
  have boundary3 : ∀ i j, H i (j+1) (X (i+1) j) ≠ 0 := fun i j => no (by revert i j; decide)
  have boundary4 : ∀ i j, H (i+1) j (X (i+1) (j+1)) = 0 := fun i j => yes (by revert i j; decide)
  have boundary5 : ∀ i j, H (i+1) j (X i (j+1)) ≠ 0 := fun i j => no (by revert i j; decide)
  have boundary6 : ∀ i j, H (i-1) j (X (i+1) (j+1)) ≠ 0 := fun i j => no (by revert i j; decide)
  have boundary7 : ∀ i j, H (i+1) (j-1) (X (i+1) (j-1)) = 0 := fun i j => yes (by revert i j; decide)
  have boundary8 : ∀ i j, H i (j-1) (X (i+1) (j-1)) = 0 := fun i j => yes (by revert i j; decide)
  have boundary9 : ∀ i j, H (i+1) j (X (i+1) (j-1)) ≠ 0 := fun i j => no (by revert i j; decide)
  have boundary10 : ∀ i j, H (i-1) (j+1) (X (i-1) (j+1)) = 0 := fun i j => yes (by revert i j; decide)
  have boundary11 : ∀ i j, H (i-1) j (X (i-1) (j+1)) = 0 := fun i j => yes (by revert i j; decide)
  have boundary12 : ∀ i j, H i (j+1) (X (i-1) (j+1)) ≠ 0 := fun i j => no (by revert i j; decide)
  have face (i j : Ix 3) (ha : a i j = 0) :
      b i j = 0 ∧ c i j = 0 ∧ d i j = 0 := by
    have e := eq.1 i j
    rw [ha, zero_smul, zero_add] at e
    have h1 : H i (j+1) (X i (j+1)) = 0 := boundary1 i j
    have h2 : H i (j+1) (X (i+1) (j+1)) = 0 := boundary2 i j
    have h3 : H i (j+1) (X (i+1) j) ≠ 0 := boundary3 i j
    have hb : b i j = 0 := by
      have h := congrArg (H i (j+1)) e
      simpa only [map_add, map_smul, map_zero, smul_eq_mul, h1, h2, mul_zero, add_zero,
        mul_eq_zero, h3, or_false] using h
    have h4 : H (i+1) j (X (i+1) (j+1)) = 0 := boundary4 i j
    have h5 : H (i+1) j (X i (j+1)) ≠ 0 := boundary5 i j
    rw [hb, zero_smul, zero_add] at e
    have hc : c i j = 0 := by
      have h := congrArg (H (i+1) j) e
      simpa only [map_add, map_smul, map_zero, smul_eq_mul, h4, mul_zero, add_zero,
        mul_eq_zero, h5, or_false] using h
    rw [hc, zero_smul, zero_add] at e
    refine ⟨hb,hc,(smul_eq_zero.mp e).resolve_right ?_⟩
    have h6 : H (i-1) j (X (i+1) (j+1)) ≠ 0 := boundary6 i j
    intro hz
    exact h6 (by rw [hz, map_zero])
  have right (i j : Ix 3) (ha : a i j = 0) : a (i+1) j = 0 := by
    have u := eq.2 (i+1) j
    rw [add_sub_cancel_right, (face i j ha).1, zero_smul, add_zero] at u
    have hc : H (i+1) (j-1) (X (i+1) (j-1)) = 0 := boundary7 i j
    have hd : H i (j-1) (X (i+1) (j-1)) = 0 := boundary8 i j
    have hn : H (i+1) j (X (i+1) (j-1)) ≠ 0 := boundary9 i j
    have t := congrArg (fun L : Cov => L (X (i+1) (j-1))) u
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      hc, hd, mul_zero, add_zero, mul_eq_zero, hn, or_false] using t
  have up (i j : Ix 3) (ha : a i j = 0) : a i (j+1) = 0 := by
    have u := eq.2 i (j+1)
    rw [add_sub_cancel_right, (face i j ha).2.1, zero_smul, add_zero] at u
    have hb : H (i-1) (j+1) (X (i-1) (j+1)) = 0 := boundary10 i j
    have hd : H (i-1) j (X (i-1) (j+1)) = 0 := boundary11 i j
    have hn : H i (j+1) (X (i-1) (j+1)) ≠ 0 := boundary12 i j
    have t := congrArg (fun L : Cov => L (X (i-1) (j+1))) u
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      hb, hd, mul_zero, add_zero, mul_eq_zero, hn, or_false] using t
  intro i j
  have first := iterateThree (fun k => a k 0 = 0) start (fun k => right k 0) i
  have allZero := iterateThree (fun k => a i k = 0) first (up i) j
  exact ⟨allZero, face i j allZero⟩
end Grid
end RankEightScope

section ShapeScope
/-!
An incidence-table classification via the shape of each face.
V indexes vertices, F faces, J nonanchor occurrences (one for each local equation).
There is no bound on genus or on the cardinalities of the three finite sets.
-/
noncomputable section
namespace Shape

structure Table (V F J : Type) where
  a : F → V
  b : F → V
  c : F → V
  owner : J → F
  d : J → V

abbrev Pt (R : Type) := Fin 3 → R
abbrev Quad (V : Type) := V × V × V × V
abbrev Coord (V : Type) := V × Fin 3

variable {V F J R : Type} (S : Table V F J)

def onFace (f : F) (v : V) : Prop :=
  v = S.a f ∨ v = S.b f ∨ v = S.c f ∨ ∃ j, S.owner j = f ∧ S.d j = v

/-- Every triple of distinct points in a face against each nonmember. -/
def test (q : Quad V) : Prop :=
  q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧
    ∃ f, onFace S f q.1 ∧ onFace S f q.2.1 ∧ onFace S f q.2.2.1 ∧ ¬onFace S f q.2.2.2

def cell (j : J) : Quad V := (S.a (S.owner j), S.b (S.owner j), S.c (S.owner j), S.d j)

/-- Signed affine volume, using the three edge columns. -/
def tr [CommRing R] (x y z : Pt R) : R :=
  x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) +
  x 2 * (y 0 * z 1 - y 1 * z 0)

def vol [CommRing R] (X : V → Pt R) (q : Quad V) : R :=
  tr (X q.2.1 - X q.1) (X q.2.2.1 - X q.1) (X q.2.2.2 - X q.1)

/-- The directional differential of the determinant in a motion U. -/
def diff [CommRing R] (X U : V → Pt R) (q : Quad V) : R :=
  tr (U q.2.1 - U q.1) (X q.2.2.1 - X q.1) (X q.2.2.2 - X q.1) +
  tr (X q.2.1 - X q.1) (U q.2.2.1 - U q.1) (X q.2.2.2 - X q.1) +
  tr (X q.2.1 - X q.1) (X q.2.2.1 - X q.1) (U q.2.2.2 - U q.1)

def unitMove [CommRing R] (p : Coord V) (v : V) (k : Fin 3) : R := by
  classical
  exact if (v,k) = p then 1 else 0

/-- A placement has the correct face incidences, with each remaining
vertex in the affine plane of the anchors. -/
def Realizes (X : V → Pt ℝ) : Prop :=
  (∀ j, ∃ s t : ℝ, ∀ k, X (S.d j) k =
    (1-s-t) * X (S.a (S.owner j)) k + s * X (S.b (S.owner j)) k + t * X (S.c (S.owner j)) k) ∧
  (∀ q, test S q → vol X q ≠ 0)

variable [Fintype J] [DecidableEq J]

def minor [CommRing R] (X : V → Pt R) (cols : J → Coord V) : R :=
  Matrix.det (Matrix.of (fun j k : J => diff X (unitMove (cols k)) (cell S j)))

/-- Full row rank of the face-coplanarity Jacobian. -/
def Legendre (X : V → Pt ℝ) : Prop := ∃ cols, minor S X cols ≠ 0

section Relations
omit [Fintype J] [DecidableEq J]
/-- The face relations act on scalar functions on the abstract vertex set. -/
def kernel (s : J → ℝ × ℝ) : Submodule ℝ (V → ℝ) where
  carrier := {x | ∀ j, x (S.d j) = (1-(s j).1-(s j).2) * x (S.a (S.owner j)) +
       (s j).1 * x (S.b (S.owner j)) + (s j).2 * x (S.c (S.owner j))}
  zero_mem' := by
    intro j
    simp
  add_mem' := by
    intro x y hx hy j
    simp only [Pi.add_apply]
    rw [hx j, hy j]
    ring
  smul_mem' := by
    intro r x hx j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx j]
    ring

/-- Fix any projection onto the scalar kernel. The classification is
independent of the complementary subspace. -/
def proj (s : J → ℝ × ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
  (kernel S s).projection (kernel S s).exists_isCompl.choose
     (kernel S s).exists_isCompl.choose_spec

lemma proj_mem (s : J → ℝ × ℝ) (x : V → ℝ) : proj S s x ∈ kernel S s :=
  Submodule.projection_apply_mem _ _

lemma proj_fixes (s : J → ℝ × ℝ) {x : V → ℝ} (h : x ∈ kernel S s) : proj S s x = x :=
  Submodule.projection_apply_of_mem_left _ h

def fit (s : J → ℝ × ℝ) (X : V → Pt ℝ) : Prop :=
  ∀ k : Fin 3, (fun v => X v k) ∈ kernel S s

theorem fit_iff (X : V → Pt ℝ) :
    (∃ s, fit S s X) ↔ (∀ j, ∃ s t : ℝ, ∀ k, X (S.d j) k =
    (1-s-t) * X (S.a (S.owner j)) k + s * X (S.b (S.owner j)) k + t * X (S.c (S.owner j)) k) := by
  constructor
  · rintro ⟨s,h⟩ j
    exact ⟨(s j).1, (s j).2, fun k => h k j⟩
  · intro h
    choose s t hst using h
    exact ⟨fun j => (s j, t j), fun k j => hst j k⟩
end Relations

open MvPolynomial
abbrev Poly (V : Type) := MvPolynomial (Coord V) ℝ

variable [Fintype V] [DecidableEq V]

/-- Three independent formal columns, each restricted by the face relations. -/
def generic (s : J → ℝ × ℝ) (v : V) (k : Fin 3) : Poly V :=
  ∑ w : V, X (w,k) * C (proj S s (Pi.single w 1) v)

def atPoint (s : J → ℝ × ℝ) (z : Coord V → ℝ) (v : V) (k : Fin 3) :=
  (eval z) (generic S s v k)

omit [Fintype J] [DecidableEq J] in
lemma atPoint_eq (s : J → ℝ × ℝ) (z : Coord V → ℝ) (v : V) (k : Fin 3) :
    atPoint S s z v k = proj S s (fun w => z (w,k)) v := by
  have h : (fun w => z (w,k)) = ∑ w : V, z (w,k) • (Pi.single w 1 : V → ℝ) := by
    ext w
    simp [Finset.sum_apply, Pi.single_apply]
  unfold atPoint generic
  rw [h, map_sum, map_sum, Finset.sum_apply]
  simp only [map_mul, eval_X, eval_C, map_smul, Pi.smul_apply, smul_eq_mul]

omit [Fintype J] [DecidableEq J] in
lemma atPoint_fit (s : J → ℝ × ℝ) (z : Coord V → ℝ) : fit S s (atPoint S s z) := by
  intro k
  simp only [atPoint_eq]
  exact proj_mem S s _

omit [Fintype J] [DecidableEq J] in
lemma atPoint_surj (s : J → ℝ × ℝ) (x : V → Pt ℝ) (h : fit S s x) :
    atPoint S s (fun y => x y.1 y.2) = x := by
  funext v k
  rw [atPoint_eq]
  exact congrFun (proj_fixes S s (h k)) v

section Eval
omit [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
lemma eval_vol (z : Coord V → ℝ) (x : V → Pt (Poly V)) (q : Quad V) :
    eval z (vol x q) = vol (fun w k => eval z (x w k)) q := by
  simp only [vol, tr, Pi.sub_apply, map_add, map_sub, map_mul]

lemma eval_diff (z : Coord V → ℝ) (x : V → Pt (Poly V)) (p : Coord V) (q : Quad V) :
    eval z (diff x (unitMove p) q) = diff (fun w k => eval z (x w k)) (unitMove p) q := by
  classical
  have h (v : V) (k : Fin 3) :
      eval z (unitMove p v k : Poly V) = (unitMove p v k : ℝ) := by
    unfold unitMove
    split <;> simp
  simp only [diff, tr, Pi.sub_apply, map_add, map_sub, map_mul, h]

lemma possible (p : Poly V) : p ≠ 0 ↔ ∃ z, eval z p ≠ 0 := by
  constructor
  · intro h
    by_contra hz
    apply h
    apply MvPolynomial.funext
    intro z
    rw [map_zero]
    exact not_not.mp (fun hn => hz ⟨z, hn⟩)
  · rintro ⟨z,h⟩ rfl
    exact h (map_zero _)
end Eval

lemma eval_minor (s : J → ℝ × ℝ) (cols : J → Coord V) (z : Coord V → ℝ) :
    eval z (minor S (generic S s) cols) = minor S (atPoint S s z) cols := by
  unfold minor
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext j k
  exact eval_diff z (generic S s) _ _

/-- This product is a polynomial in formal letters. It detects exactly
the shape assignments in which all given triples separate nonmembers. -/
def guard (s : J → ℝ × ℝ) : Poly V := by
  classical
  exact ∏ q ∈ Finset.univ.filter (test S), vol (generic S s) q

omit [Fintype J] [DecidableEq J] in
lemma guard_good (s : J → ℝ × ℝ) (z : Coord V → ℝ) :
    eval z (guard S s) ≠ 0 ↔ Realizes S (atPoint S s z) := by
  classical
  have hp := (fit_iff S (atPoint S s z)).mp ⟨s, atPoint_fit S s z⟩
  rw [Realizes, and_iff_right hp]
  simp only [guard, map_prod, Finset.prod_ne_zero_iff, Finset.mem_filter,
    Finset.mem_univ, true_and, eval_vol]
  rfl

omit [Fintype J] [DecidableEq J] in
theorem feasible :
    (∃ x, Realizes S x) ↔ ∃ s, guard S s ≠ 0 := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨s,h⟩ := (fit_iff S x).mpr hx.1
    refine ⟨s,(possible _).mpr ⟨fun y => x y.1 y.2,(guard_good S s _).mpr ?_⟩⟩
    rw [atPoint_surj S s x h]
    exact hx
  · rintro ⟨s,hs⟩
    obtain ⟨z,hz⟩ := (possible _).mp hs
    exact ⟨_, (guard_good S s z).mp hz⟩

theorem regular :
    (∃ x, Realizes S x ∧ Legendre S x) ↔
    ∃ s, guard S s ≠ 0 ∧ ∃ cols, minor S (generic S s) cols ≠ 0 := by
  constructor
  · rintro ⟨x,hx,cols,hc⟩
    obtain ⟨s,h⟩ := (fit_iff S x).mpr hx.1
    let z : Coord V → ℝ := fun y => x y.1 y.2
    have he : atPoint S s z = x := atPoint_surj S s x h
    refine ⟨s, (possible _).mpr ⟨z,(guard_good S s z).mpr (he.symm ▸ hx)⟩,
      cols,(possible _).mpr ⟨z,?_⟩⟩
    rwa [eval_minor, he]
  · rintro ⟨s,hs,cols,hc⟩
    obtain ⟨z,hz⟩ := (possible _).mp (mul_ne_zero hs hc)
    rw [map_mul, eval_minor] at hz
    exact ⟨_, (guard_good S s z).mp (left_ne_zero_of_mul hz), cols, right_ne_zero_of_mul hz⟩

/-- For arbitrary finite face sizes, classify the maps that are realizable
but dependent at every realization, using only the two shape polynomials. -/
theorem classify :
    ((∃ x, Realizes S x) ∧ ∀ x, Realizes S x → ¬ Legendre S x) ↔
    ((∃ s, guard S s ≠ 0) ∧ ∀ s, guard S s ≠ 0 → ∀ cols, minor S (generic S s) cols = 0) := by
  rw [feasible]
  have h := not_congr (regular S)
  push Not at h
  exact and_congr_right' h

end Shape
end
end ShapeScope

section TransportScope
/-!
Compress an arbitrary homogeneous flag system by paths of nonzero
transfers. E indexes retained flags, R the root flags and B the
equilibrium tests. Only tree transfers are used to compress, so all
remaining consistency tests must still be enforced.
-/
noncomputable section
namespace Transport
variable {E R B : Type}

structure Routing (E R : Type) where
  link : E → E → Prop
  root : R → E
  key : E → R
  section_key : ∀ r, key (root r) = r
  reach : ∀ e, Relation.ReflTransGen link e (root (key e))
  scale : E → ℝ
  nz : ∀ e, scale e ≠ 0

variable (T : Routing E R) (M : (E → ℝ) →ₗ[ℝ] (B → ℝ))

def transfers : Prop :=
  ∀ x ∈ LinearMap.ker M, ∀ e f, T.link e f → x e * T.scale f = x f * T.scale e

def readRoot : (E → ℝ) →ₗ[ℝ] (R → ℝ) where
  toFun x r := x (T.root r) / T.scale (T.root r)
  map_add' x y := by ext r; simp [add_div]
  map_smul' c x := by ext r; simp [mul_div_assoc]

def expand : (R → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun a e := a (T.key e) * T.scale e
  map_add' x y := by ext e; simp [add_mul]
  map_smul' c x := by ext e; simp [mul_assoc]

theorem recover (a : R → ℝ) : readRoot T (expand T a) = a := by
  ext r
  change a (T.key (T.root r)) * T.scale (T.root r) / T.scale (T.root r) = a r
  rw [T.section_key, mul_div_cancel_right₀ _ (T.nz _)]

theorem propagate (ok : transfers T M) (x : E → ℝ) (h : x ∈ LinearMap.ker M)
    (e f : E) (p : Relation.ReflTransGen T.link e f) :
    x e / T.scale e = x f / T.scale f := by
  induction p with
  | refl => rfl
  | tail _ step ih =>
    exact ih.trans ((div_eq_div_iff (T.nz _) (T.nz _)).mpr (ok x h _ _ step))

theorem reconstruct (ok : transfers T M) (x : E → ℝ) (h : x ∈ LinearMap.ker M) :
    expand T (readRoot T x) = x := by
  ext e
  change (x (T.root (T.key e)) / T.scale (T.root (T.key e))) * T.scale e = x e
  rw [← propagate T M ok x h _ _ (T.reach e), div_mul_cancel₀ _ (T.nz _)]

/-- Every original stress, including the zero stress, has a unique compressed
representation. This preserves the whole defect, including higher nullities. -/
def reduced (ok : transfers T M) :
    LinearMap.ker M ≃ₗ[ℝ] LinearMap.ker (M.comp (expand T)) where
  toFun x := ⟨readRoot T x.val, by
    change M (expand T (readRoot T x.val)) = 0
    rw [reconstruct T M ok _ x.property]
    exact x.property⟩
  invFun a := ⟨expand T a.val, a.property⟩
  left_inv x := Subtype.ext (reconstruct T M ok x.val x.property)
  right_inv a := Subtype.ext (recover T a.val)
  map_add' x y := Subtype.ext (map_add (readRoot T) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (readRoot T) c x.val)

theorem defect (ok : transfers T M) :
    Module.finrank ℝ (LinearMap.ker M) =
    Module.finrank ℝ (LinearMap.ker (M.comp (expand T))) :=
  (reduced T M ok).finrank_eq

/-- The Euler and corner-count inequalities in integer form. A is positive
degree excess, J is boundary excess, t counts isolated degree-three triples,
and d counts exceptional four-valent vertices. -/
theorem size (h A J t d : ℕ)
    (euler : A + J + 8 = 8*h + t) (corners : 2*t ≤ J) (sectors : 4*d ≤ 3*J) :
    1 ≤ h ∧ 2*A + J + 16 ≤ 16*h ∧ 5*A + 3*t + 4*d ≤ 72*(h-1) ∧
      (h = 1 → A = 0 ∧ t = 0 ∧ J = 0 ∧ d = 0) := by
  omega

/-- Counting the two types of exceptional point corners together yields
a stronger bound than counting the types separately. -/
theorem joint_size (h A J t d : ℕ)
    (euler : A + J + 8 = 8*h + t) (corners : 6*t + 4*d ≤ 3*J) :
    A + t + d ≤ 8*(h-1) ∧ 5*A + 3*t + 4*d ≤ 40*(h-1) := by
  omega
end Transport
end
end TransportScope

section AuditScope
namespace LegendreMap
/-- The rectangular classification, exact nine-face defect, face-shape
criterion for arbitrary incidence tables, transport and numerical bound. -/
theorem classification :
(∀ p q : ℕ, 3 ≤ p → 3 ≤ q →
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
     (h = 1 → A = 0 ∧ t = 0 ∧ J = 0 ∧ d = 0))
    := by
  refine ⟨?_, Grid.drop_one, ?_, ?_, Transport.size⟩
  · intro p q hp hq
    exact ⟨Grid.realized p q hp hq, Grid.classify p q hp hq⟩
  · intro V F J _ _ _ _ S
    exact Shape.classify S
  · intro E R B T M h
    exact Transport.defect T M h
end LegendreMap

namespace Shape
/-- The formula used in each Jacobian entry is the first-order term of the
actual coplanarity polynomial. The higher terms are displayed as well. -/
theorem vol_motion {V : Type} (x y : V → Pt ℝ) (q : Quad V) (u : ℝ) :
    vol (x + u • y) q = vol x q + u * diff x y q +
      u^2 * diff y x q + u^3 * vol y q := by
  simp only [vol, diff, tr, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring
end Shape
end AuditScope

section PrimeLabelsScope
/-!
For a fixed real parameter locus, take the finitely many minimal primes of its
rational vanishing ideal. On each label every finite family of open tests can
be processed independently. Coefficients within a test are alternatives.
-/
noncomputable section
namespace PrimeLabels

open MvPolynomial

variable {σ ι : Type}
abbrev Pol (σ : Type) := MvPolynomial σ ℚ

def labels (A : Set (σ → ℝ)) : Set (Ideal (Pol σ)) :=
  (vanishingIdeal ℚ A).minimalPrimes

theorem finite [Finite σ] (A : Set (σ → ℝ)) : (labels A).Finite :=
  Ideal.finite_minimalPrimes_of_isNoetherianRing _ _

def passes (T : ι → Set (Pol σ)) (x : σ → ℝ) : Prop :=
  ∀ i, ∃ f ∈ T i, aeval x f ≠ 0

def survives (T : ι → Set (Pol σ)) (P : Ideal (Pol σ)) : Prop :=
  ∀ i, ∃ f ∈ T i, f ∉ P

theorem lift_point {A : Set (σ → ℝ)} {x : σ → ℝ} (hx : x ∈ A) :
    ∃ P ∈ labels A, ∀ f : Pol σ, aeval x f ≠ 0 → f ∉ P := by
  have h : vanishingIdeal ℚ A ≤ vanishingIdeal ℚ ({x} : Set (σ → ℝ)) :=
    vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr hx)
  obtain ⟨P, hp, hle⟩ := Ideal.exists_minimalPrimes_le h
  refine ⟨P, hp, ?_⟩
  intro f hf hin
  exact hf ((mem_vanishingIdeal_singleton_iff x f).mp (hle hin))

theorem specialize {A : Set (σ → ℝ)} {P : Ideal (Pol σ)} (hP : P ∈ labels A)
    {f : Pol σ} (hf : f ∉ P) : ∃ x ∈ A, aeval x f ≠ 0 := by
  by_contra h
  apply hf
  have hm : f ∈ vanishingIdeal ℚ A := by
    intro x hx
    by_contra hn
    exact h ⟨x, hx, hn⟩
  exact hP.1.2 hm

theorem specialize_tests [Fintype ι] {A : Set (σ → ℝ)} {P : Ideal (Pol σ)}
    (hP : P ∈ labels A) {T : ι → Set (Pol σ)} (ht : survives T P)
    {g : Pol σ} (hg : g ∉ P) :
    ∃ x ∈ A, passes T x ∧ aeval x g ≠ 0 := by
  classical
  have hp : P.IsPrime := hP.1.1
  unfold survives at ht
  choose f hf using ht
  have hm : (∏ i, f i) ∉ P := by
    intro he
    obtain ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp he
    exact (hf i).2 hi
  obtain ⟨x,hx,hne⟩ := specialize hP
    (show (∏ i, f i) * g ∉ P from fun h => (hp.mem_or_mem h).elim hm hg)
  rw [map_mul, map_prod] at hne
  refine ⟨x, hx, ?_, right_ne_zero_of_mul hne⟩
  intro i
  exact ⟨f i, (hf i).1, (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hne)) i
    (Finset.mem_univ _)⟩

theorem feasibility [Fintype ι] (A : Set (σ → ℝ)) (T : ι → Set (Pol σ)) :
    (∃ x ∈ A, passes T x) ↔ ∃ P ∈ labels A, survives T P := by
  constructor
  · rintro ⟨x, hx, ht⟩
    obtain ⟨P,hP,h⟩ := lift_point hx
    refine ⟨P, hP, ?_⟩
    intro i
    obtain ⟨f, hf, hne⟩ := ht i
    exact ⟨f, hf, h f hne⟩
  · rintro ⟨P, hP, ht⟩
    have hp : P.IsPrime := hP.1.1
    obtain ⟨x, hx, h, _⟩ := specialize_tests hP ht (P.ne_top_iff_one.mp hp.ne_top)
    exact ⟨x, hx, h⟩

def freeLabel (G : Set (Pol σ)) (P : Ideal (Pol σ)) : Prop := ∃ g ∈ G, g ∉ P

theorem success [Fintype ι] (A : Set (σ → ℝ)) (T : ι → Set (Pol σ)) (G : Set (Pol σ)) :
    (∃ x ∈ A, passes T x ∧ ∃ g ∈ G, aeval x g ≠ 0) ↔
    ∃ P ∈ labels A, survives T P ∧ freeLabel G P := by
  constructor
  · rintro ⟨x, hx, ht, g, hg, hn⟩
    obtain ⟨P, hP, h⟩ := lift_point hx
    refine ⟨P, hP, ?_, g, hg, h g hn⟩
    intro i
    obtain ⟨f, hf, hne⟩ := ht i
    exact ⟨f, hf, h f hne⟩
  · rintro ⟨P, hP, ht, g, hg, hn⟩
    obtain ⟨x,hx,h,hne⟩ := specialize_tests hP ht hn
    exact ⟨x,hx,h,g,hg,hne⟩

/-- Keep at least one second-color label and cover the entire first color. -/
def pattern (A : Set (σ → ℝ)) (T : ι → Set (Pol σ)) (G : Set (Pol σ)) : Prop :=
  (∃ P ∈ labels A, survives T P ∧ ¬ freeLabel G P) ∧
  ∀ P ∈ labels A, freeLabel G P → ∃ i, ∀ f ∈ T i, f ∈ P

theorem rule [Fintype ι] (A : Set (σ → ℝ)) (T : ι → Set (Pol σ)) (G : Set (Pol σ)) :
    ((∃ x ∈ A, passes T x) ∧ ¬ (∃ x ∈ A, passes T x ∧ ∃ g ∈ G, aeval x g ≠ 0)) ↔
    pattern A T G := by
  classical
  rw [feasibility, success]
  constructor
  · rintro ⟨⟨P, hP, ht⟩, h⟩
    refine ⟨⟨P,hP,ht,fun hf => h ⟨P,hP,ht,hf⟩⟩, ?_⟩
    intro Q hQ hf
    have hs : ¬ survives T Q := fun hs => h ⟨Q,hQ,hs,hf⟩
    unfold survives at hs
    push Not at hs
    exact hs
  · rintro ⟨⟨P,hP,ht,_⟩,h⟩
    refine ⟨⟨P,hP,ht⟩, ?_⟩
    rintro ⟨Q,hQ,hq,hf⟩
    obtain ⟨i,hi⟩ := h Q hQ hf
    obtain ⟨f, hfi, hn⟩ := hq i
    exact hn (hi f hfi)

end PrimeLabels
end
end PrimeLabelsScope

section FaceAtlasScope
/-! Transfer the finite prime-label rule to arbitrary face tables, before
any external incidences are excluded. Triangular additions and nonincidence
requirements change only the tests on this list of components. -/
noncomputable section
namespace FaceAtlas
open MvPolynomial Shape PrimeLabels

variable {V F J : Type}

abbrev RingFor (V : Type) := Pol (Coord V)
def letters (v : V) (k : Fin 3) : RingFor V := X (v,k)
def points (z : Coord V → ℝ) (v : V) (k : Fin 3) := z (v,k)

def base (C : J → Quad V) : Set (Coord V → ℝ) :=
  {z | ∀ j, ∃ s t : ℝ, ∀ k, points z (C j).2.2.2 k =
    (1-s-t) * points z (C j).1 k + s * points z (C j).2.1 k + t * points z (C j).2.2.1 k}

def tests (S : Table V F J) (q : {q // test S q}) : Set (RingFor V) :=
  {vol letters q.val}

lemma eval_volume (z : Coord V → ℝ) (q : Quad V) :
    aeval z (vol letters q : RingFor V) = vol (points z) q := by
  simp only [vol, tr, Pi.sub_apply, map_add, map_sub, map_mul, letters, aeval_X, points]

lemma eval_entry (z : Coord V → ℝ) (p : Coord V) (q : Quad V) :
    aeval z (diff letters (unitMove p) q : RingFor V) = diff (points z) (unitMove p) q := by
  classical
  have h (v : V) (k : Fin 3) :
      aeval z (unitMove p v k : RingFor V) = (unitMove p v k : ℝ) := by
    unfold unitMove
    split <;> simp
  simp only [diff, tr, Pi.sub_apply, map_add, map_sub, map_mul, h, letters, aeval_X, points]

lemma guarded (S : Table V F J) (z : Coord V → ℝ) :
    z ∈ base (cell S) ∧ passes (tests S) z ↔ Realizes S (points z) := by
  constructor
  · rintro ⟨hc, ht⟩
    refine ⟨hc, ?_⟩
    intro q hq
    obtain ⟨p,hp,hn⟩ := ht ⟨q,hq⟩
    have he : p = vol letters q := hp
    rw [he, eval_volume] at hn
    exact hn
  · rintro ⟨hc, ht⟩
    refine ⟨hc, ?_⟩
    intro q
    exact ⟨vol letters q.val, rfl, by rw [eval_volume]; exact ht q.val q.property⟩

variable [Fintype J] [DecidableEq J]

def rows (C : J → Quad V) (cols : J → Coord V) : RingFor V :=
  Matrix.det (Matrix.of (fun j k : J => diff letters (unitMove (cols k)) (C j)))

def regularPolys (C : J → Quad V) : Set (RingFor V) := Set.range (rows C)

lemma eval_rows (S : Table V F J) (z : Coord V → ℝ) (cols : J → Coord V) :
    aeval z (rows (cell S) cols) = minor S (points z) cols := by
  unfold rows minor
  rw [AlgHom.map_det]
  apply congrArg Matrix.det
  ext j k
  exact eval_entry z _ _

lemma regular_iff (S : Table V F J) (z : Coord V → ℝ) :
    (∃ f ∈ regularPolys (cell S), aeval z f ≠ 0) ↔ Legendre S (points z) := by
  constructor
  · rintro ⟨f, ⟨cols,rfl⟩, h⟩
    exact ⟨cols, by rwa [eval_rows] at h⟩
  · rintro ⟨cols,h⟩
    exact ⟨rows (cell S) cols, ⟨cols,rfl⟩, by rwa [eval_rows]⟩

/-- The list is fixed by the nontriangular rows. The remaining
incidence restrictions act by covering subsets of that finite list. -/
theorem classify [Fintype V] (S : Table V F J) :
    (labels (base (cell S))).Finite ∧
    (((∃ x, Realizes S x) ∧ ∀ x, Realizes S x → ¬ Legendre S x) ↔
      pattern (base (cell S)) (tests S) (regularPolys (cell S))) := by
  classical
  refine ⟨PrimeLabels.finite _, ?_⟩
  rw [← rule]
  constructor
  · rintro ⟨⟨x,hx⟩,hs⟩
    let z : Coord V → ℝ := fun p => x p.1 p.2
    have h := (guarded S z).mpr hx
    refine ⟨⟨z,h.1,h.2⟩, ?_⟩
    rintro ⟨y,hy,hg,hr⟩
    exact hs _ ((guarded S y).mp ⟨hy,hg⟩) ((regular_iff S y).mp hr)
  · rintro ⟨⟨z,hz,hg⟩,hs⟩
    refine ⟨⟨points z, (guarded S z).mp ⟨hz,hg⟩⟩, ?_⟩
    intro x hx hr
    let y : Coord V → ℝ := fun p => x p.1 p.2
    have h := (guarded S y).mpr hx
    exact hs ⟨y,h.1,h.2,(regular_iff S y).mpr hr⟩

end FaceAtlas
end
end FaceAtlasScope

section LocalBoundScope
/-! A generic point of a component of m equations in a regular ring has
at most m independent first-order conditions, including all consequences.
The differential may be evaluated on any collection of test directions. -/
noncomputable section
namespace LocalBound
open IsLocalRing IsLocalization
open scoped nonZeroDivisors

variable {R : Type} [CommRing R] {E : Type} [Fintype E]

theorem generators [IsRegularRing R] (a : E → R)
    (P : Ideal R) [P.IsPrime] (h : P ∈ (Ideal.span (Set.range a)).minimalPrimes) :
    ∃ t : Finset R, t.card ≤ Fintype.card E ∧ (↑t : Set R) ⊆ P ∧
      ∀ x ∈ P, ∃ r ∉ P, r * x ∈ Ideal.span (↑t : Set R) := by
  classical
  let L := Localization.AtPrime P
  let m := maximalIdeal L
  obtain ⟨s,hs,hs'⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (p := m) m.fg_of_isNoetherianRing
  have hh : P.height ≤ (Fintype.card E : ℕ∞) := by
    have ht := Ideal.height_le_card_of_mem_minimalPrimes_span_finset
      (p := P) (s := Finset.univ.image a) (by simpa using h)
    exact ht.trans (by exact_mod_cast (Finset.card_image_le.trans (Finset.card_univ.le)))
  have hsize : s.card ≤ Fintype.card E := by
    have eq : (m.spanFinrank : WithBot ℕ∞) = (P.height : WithBot ℕ∞) :=
      (IsRegularLocalRing.spanFinrank_maximalIdeal (R := L)).trans
        (IsLocalization.AtPrime.ringKrullDim_eq_height P L)
    rw [hs]
    have hb : (m.spanFinrank : WithBot ℕ∞) ≤ (Fintype.card E : WithBot ℕ∞) := by
      rw [eq]
      exact_mod_cast hh
    exact_mod_cast hb
  choose f g he using fun x : s => IsLocalization.exists_mk'_eq P.primeCompl (x.val : L)
  let t := Finset.univ.image f
  have ht (x : s) : f x ∈ t := Finset.mem_image.mpr ⟨x, Finset.mem_univ _,rfl⟩
  have mem (x : s) : f x ∈ P := by
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff L P (f x)).mp
    rw [← IsLocalization.mk'_mem_iff (y := g x), he]
    change x.val ∈ m
    rw [← hs']
    exact Submodule.subset_span x.property
  have hm : m ≤ (Ideal.span (↑t : Set R)).map (algebraMap R L) := by
    rw [← hs']
    apply Submodule.span_le.mpr
    intro x hx
    have hz : IsLocalization.mk' L (f ⟨x,hx⟩) (g ⟨x,hx⟩) ∈
        (Ideal.span (↑t : Set R)).map (algebraMap R L) :=
      IsLocalization.mk'_mem_iff.mpr (Ideal.mem_map_of_mem _ (Ideal.subset_span (ht ⟨x,hx⟩)))
    rw [he] at hz
    exact hz
  refine ⟨t, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simpa using hsize)
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact mem y
  · intro x hx
    have hx' : algebraMap R L x ∈ m :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff L P x).mpr hx
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl L _ x).mp (hm hx')

variable {K N : Type} [Field K] [AddCommGroup N] [Module K N]

theorem differential_bound [IsRegularRing R] (a : E → R)
    (P : Ideal R) [P.IsPrime] (h : P ∈ (Ideal.span (Set.range a)).minimalPrimes)
    (π : R →+* K) (hπ : ∀ x, π x = 0 ↔ x ∈ P)
    (d : R → N) (dz : d 0 = 0) (da : ∀ x y, d (x+y) = d x + d y)
    (dm : ∀ x y, d (x*y) = π x • d y + π y • d x)
    {ι : Type} [Fintype ι] (b : ι → N) (hb : LinearIndependent K b)
    (inside : ∀ i, b i ∈ Submodule.span K (d '' (P : Set R))) :
    Fintype.card ι ≤ Fintype.card E := by
  classical
  obtain ⟨t,ht,hs,gen⟩ := generators a P h
  let W := Submodule.span K (↑(t.image d) : Set N)
  have w : ∀ x ∈ Ideal.span (↑t : Set R), x ∈ P ∧ d x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      exact ⟨hs hx, Submodule.subset_span (Finset.mem_image.mpr ⟨x,hx,rfl⟩)⟩
    | zero => exact ⟨P.zero_mem, dz.symm ▸ W.zero_mem⟩
    | add x y _ _ hx hy =>
      exact ⟨P.add_mem hx.1 hy.1, by rw [da]; exact W.add_mem hx.2 hy.2⟩
    | smul c x _ hx =>
      refine ⟨P.smul_mem c hx.1, ?_⟩
      rw [smul_eq_mul, dm, (hπ x).mpr hx.1, zero_smul, add_zero]
      exact W.smul_mem _ hx.2
  have span : Submodule.span K (d '' (P : Set R)) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨r, hr, he⟩ := gen x hx
    have e := (w _ he).2
    rw [dm, (hπ x).mpr hx, zero_smul, add_zero] at e
    have hn : π r ≠ 0 := mt (hπ r).mp hr
    have e' := W.smul_mem (π r)⁻¹ e
    rwa [inv_smul_smul₀ hn] at e'
  have hh : Set.range b ≤ W := by
    rintro _ ⟨i,rfl⟩
    exact span (inside i)
  have k := linearIndependent_le_span_aux' b hb (↑(t.image d) : Set N) hh
  exact k.trans ((Fintype.card_coe (t.image d)).le.trans (Finset.card_image_le.trans ht))

/-- Simultaneously clear denominators of all coefficients in a residue field. -/
theorem liftCoeffs (P : Ideal R) [P.IsPrime] (w : E → P.ResidueField) :
    ∃ c : P.ResidueField, c ≠ 0 ∧
      ∃ u : E → R, ∀ i, algebraMap R P.ResidueField (u i) = c * w i := by
  classical
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (R ⧸ P)) w
  refine ⟨algebraMap (R ⧸ P) P.ResidueField b.val, ?_, ?_⟩
  · exact map_ne_zero_of_mem_nonZeroDivisors _ P.injective_algebraMap_quotient_residueField b.property
  · have hh : ∀ i, ∃ u : R, algebraMap R P.ResidueField u =
        algebraMap (R ⧸ P) P.ResidueField b.val * w i := by
      intro i
      obtain ⟨a,ha⟩ := hb i
      obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [Algebra.smul_def] at ha
      exact ⟨u,ha⟩
    choose u hu using hh
    exact ⟨u,hu⟩

end LocalBound
end
end LocalBoundScope

section TwoTestsScope
/-! Two further independent equations on the common tangent, detected by
a triangular two by two set of evaluations. -/
noncomputable section
namespace TwoTests

variable {E M K : Type} [Fintype E] [Field K]

def relation (J : E → M → K) (w : E → K) : Prop :=
  ∀ v, ∑ i, w i * J i v = 0

def tangent (J : E → M → K) (v : M) : Prop := ∀ i, J i v = 0

def augmented [DecidableEq E] (J : E → M → K) (i : E) (A B : M → K) :
    Option E → M → K
  | none => A
  | some j => J j + if j = i then B else 0

theorem evaluate [DecidableEq E] (J : E → M → K) (i : E) (A B : M → K)
    (c : Option E → K) (v : M) :
    (∑ j, c j • augmented J i A B j) v =
      c none * A v + ((∑ j, c (some j) * J j v) + c (some i) * B v) := by
  rw [Fintype.sum_option]
  simp only [augmented, smul_add, Finset.sum_add_distrib, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have hi (x : E) : (if x = i then B else (0 : M → K)) v =
      if x = i then B v else 0 := by split <;> rfl
  simp [hi, mul_ite]

theorem independent [DecidableEq E] (J : E → M → K) (i : E)
    (propagate : ∀ w, relation J w → w i = 0 → ∀ e, w e = 0)
    (A B : M → K) (s t : M)
    (hs : tangent J s) (ht : tangent J t)
    (hAs : A s ≠ 0) (hBs : B s = 0) (hBt : B t ≠ 0) :
    LinearIndependent K (augmented J i A B) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h (v : M) :
      c none * A v + ((∑ j, c (some j) * J j v) + c (some i) * B v) = 0 := by
    rw [← evaluate, hc]
    rfl
  have ha : c none = 0 := by
    have hh := h s
    simp only [hs _, mul_zero, Finset.sum_const_zero, hBs, add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_right hAs
  have hb : c (some i) = 0 := by
    have hh := h t
    simp only [ha, zero_mul, ht _, mul_zero, Finset.sum_const_zero, zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_right hBt
  have hr : relation J (fun j => c (some j)) := by
    intro v
    simpa only [ha, hb, zero_mul, add_zero, zero_add] using h v
  rintro (_|j)
  · exact ha
  · exact propagate _ hr hb j

end TwoTests
end
end TwoTestsScope

section QuadraticSystemScope
/-! A quadratic system is a list of sums of products of two coordinates.
For point and plane incidences each list has four terms. -/
noncomputable section
namespace QuadraticSystem
open MvPolynomial TwoTests

variable {σ E A R B K : Type} [Fintype A] [CommRing R] [Field B] [Field K]

structure System (σ E A : Type) where
  left : E → A → σ
  right : E → A → σ

namespace System
variable (S : System σ E A)

def eqn (x : σ → R) (e : E) : R := ∑ a, x (S.left e a) * x (S.right e a)

def row (x : σ → R) (e : E) (u : σ → R) : R :=
  ∑ a, (x (S.left e a) * u (S.right e a) + x (S.right e a) * u (S.left e a))

theorem row_scale (x : σ → R) (e : E) (u : σ → R) (b : R) :
    S.row x e (b • u) = b * S.row x e u := by
  unfold row
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem scale_row (x : σ → R) (e : E) (u : σ → R) (b : R) :
    S.row (b • x) e u = b * S.row x e u := by
  unfold row
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

variable [Fintype E]

def second (w : E → R) (u v : σ → R) : R :=
  ∑ e, w e * S.row u e v

lemma second_scale (w : E → R) (u v : σ → R) (a b : R) :
    S.second (a • w) (b • u) v = (a*b) * S.second w u v := by
  unfold second
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [S.scale_row, Pi.smul_apply, smul_eq_mul]
  ring

lemma relation_scale {x : σ → K} {w : E → K} (hw : relation (S.row x) w) (c : K) :
    relation (S.row x) (c • w) := by
  intro v
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hw v, mul_zero]

omit [Fintype E] in
lemma tangent_scale {x u : σ → K} (hu : tangent (S.row x) u) (c : K) :
    tangent (S.row x) (c • u) := fun e => by rw [S.row_scale, hu e, mul_zero]

end System

variable [Fintype σ]
abbrev Pol (σ B : Type) [Field B] := MvPolynomial σ B

variable (π : Pol σ B →+* K)

def grad (f : Pol σ B) (u : σ → K) : K :=
  ∑ i, π (pderiv i f) * u i

lemma grad_zero : grad π 0 = 0 := by
  ext u
  simp [grad]

lemma grad_add (f g : Pol σ B) : grad π (f+g) = grad π f + grad π g := by
  ext u
  simp only [grad, map_add, add_mul, Finset.sum_add_distrib, Pi.add_apply]

lemma grad_mul (f g : Pol σ B) :
    grad π (f*g) = π f • grad π g + π g • grad π f := by
  ext u
  simp only [grad, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
    mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, Pi.add_apply, Pi.smul_apply]

lemma grad_sum {ι : Type} [Fintype ι] (f : ι → Pol σ B) (u : σ → K) :
    grad π (∑ i, f i) u = ∑ i, grad π (f i) u := by
  simp only [grad, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

lemma grad_X (i : σ) (u : σ → K) : grad π (X i) u = u i := by
  classical
  simp [grad, pderiv_X, Pi.single_apply, apply_ite]

namespace System
variable (S : System σ E A)

def coords (π : Pol σ B →+* K) (i : σ) := π (X i)

lemma grad_eqn (e : E) :
    grad π (S.eqn (X : σ → Pol σ B) e) = S.row (coords π) e := by
  ext u
  simp only [eqn, grad_sum, grad_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    grad_X, row, coords]

omit [Fintype σ] in
lemma eval_row (s : σ → Pol σ B) (e : E) :
    π (S.row X e s) = S.row (coords π) e (π ∘ s) := by
  simp only [row, map_sum, map_add, map_mul, coords, Function.comp_apply]

lemma grad_row (s : σ → Pol σ B) (e : E) (v : σ → K) :
    grad π (S.row X e s) v =
      S.row (coords π) e (fun i => grad π (s i) v) + S.row (π ∘ s) e v := by
  unfold row
  rw [grad_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [grad_add, grad_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, grad_X,
    coords, Function.comp_apply]
  ring

variable [Fintype E]

def consequence (w : E → Pol σ B) (s : σ → Pol σ B) : Pol σ B :=
  ∑ e, w e * S.row X e s

omit [Fintype σ] in
lemma consequence_zero (w : E → Pol σ B) (s : σ → Pol σ B)
    (hs : tangent (S.row (coords π)) (π ∘ s)) :
    π (S.consequence w s) = 0 := by
  simp only [consequence, map_sum, map_mul, eval_row, hs _, mul_zero, Finset.sum_const_zero]

lemma grad_consequence (w : E → Pol σ B) (s : σ → Pol σ B)
    (hw : relation (S.row (coords π)) (π ∘ w))
    (hs : tangent (S.row (coords π)) (π ∘ s)) :
    grad π (S.consequence w s) = S.second (π ∘ w) (π ∘ s) := by
  ext v
  unfold consequence
  rw [grad_sum]
  have h := hw (fun i => grad π (s i) v)
  simp only [Function.comp_apply] at h
  simp only [grad_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eval_row, hs _,
    zero_mul, add_zero, grad_row, mul_add, Finset.sum_add_distrib, h, zero_add, second,
    Function.comp_apply]

end System
end QuadraticSystem
end
end QuadraticSystemScope

section PrimeRankScope
/-! A field-independent critical-point criterion applied to a minimal
prime of a list of quadrics. The second-order test works over the
residue field of the component. -/
noncomputable section
namespace QuadraticSystem.System
open MvPolynomial TwoTests

variable {σ E A B : Type} [Fintype σ] [Fintype E] [Fintype A] [Field B]
    (S : System σ E A)

abbrev Ambient (σ B : Type) [Field B] := MvPolynomial σ B

def ideal (S : System σ E A) (B : Type) [Field B] : Ideal (Ambient σ B) :=
  Ideal.span (Set.range (S.eqn X))

variable (P : Ideal (Ambient σ B)) [P.IsPrime]

abbrev generic := coords (algebraMap (Ambient σ B) P.ResidueField)

def conormals :=
  Submodule.span P.ResidueField
    (grad (algebraMap (Ambient σ B) P.ResidueField) '' (P : Set (Ambient σ B)))

omit [Fintype E] in
theorem row_in (hP : P ∈ (S.ideal B).minimalPrimes) (e : E) :
    S.row (generic P) e ∈ conormals P := by
  have hm : S.eqn X e ∈ P := hP.1.2 (Ideal.subset_span (Set.mem_range_self e))
  exact Submodule.subset_span ⟨S.eqn X e, hm, S.grad_eqn _ e⟩

theorem secondary_in (w : E → P.ResidueField) (u : σ → P.ResidueField)
    (hw : relation (S.row (generic P)) w)
    (hu : tangent (S.row (generic P)) u) :
    S.second w u ∈ conormals P := by
  let π := algebraMap (Ambient σ B) P.ResidueField
  obtain ⟨c,hc,t,ht⟩ := LocalBound.liftCoeffs P w
  obtain ⟨d,hd,s,hs⟩ := LocalBound.liftCoeffs P u
  have he : π ∘ t = c • w := funext ht
  have hf : π ∘ s = d • u := funext hs
  have hw' : relation (S.row (coords π)) (π ∘ t) := by
    rw [he]
    exact S.relation_scale hw c
  have hu' : tangent (S.row (coords π)) (π ∘ s) := by
    rw [hf]
    exact S.tangent_scale hu d
  have hm : S.consequence t s ∈ P :=
    Ideal.algebraMap_residueField_eq_zero.mp (S.consequence_zero π t s hu')
  have hov : grad π (S.consequence t s) = (c*d) • S.second w u := by
    rw [S.grad_consequence π t s hw' hu', he, hf]
    exact funext (fun v => S.second_scale w u v c d)
  have hmem : (c*d) • S.second w u ∈ conormals P :=
    Submodule.subset_span ⟨_, hm, hov⟩
  have h := (conormals P).smul_mem (c*d)⁻¹ hmem
  rwa [inv_smul_smul₀ (mul_ne_zero hc hd)] at h

/-- If the rows other than one are independent at a component, there
cannot be a triangular order-two mixed minor at a stressed generic point. -/
theorem no_mixed (hP : P ∈ (S.ideal B).minimalPrimes)
    (i : E) (w : E → P.ResidueField)
    (propagate : ∀ c, relation (S.row (generic P)) c → c i = 0 → ∀ e, c e = 0)
    (hw : relation (S.row (generic P)) w)
    (u v s t : σ → P.ResidueField)
    (hu : tangent (S.row (generic P)) u) (hv : tangent (S.row (generic P)) v)
    (hs : tangent (S.row (generic P)) s) (ht : tangent (S.row (generic P)) t)
    (hus : S.second w u s ≠ 0) (hvs : S.second w v s = 0)
    (hvt : S.second w v t ≠ 0) : False := by
  classical
  let π := algebraMap (Ambient σ B) P.ResidueField
  have H := TwoTests.independent _ i propagate _ _ s t hs ht hus hvs hvt
  have sub : ∀ j, augmented (S.row (generic P)) i (S.second w u) (S.second w v) j
      ∈ conormals P := by
    rintro (_|j)
    · exact S.secondary_in P w u hw hu
    · change S.row (generic P) j + (if j = i then S.second w v else 0) ∈ conormals P
      refine (conormals P).add_mem (S.row_in P hP j) ?_
      split
      · exact S.secondary_in P w v hw hv
      · exact (conormals P).zero_mem
  have hcard := LocalBound.differential_bound (S.eqn X) P hP π
    (fun _ => Ideal.algebraMap_residueField_eq_zero) (grad π)
    (grad_zero π) (grad_add π) (grad_mul π) _ H sub
  rw [Fintype.card_option] at hcard
  exact (Nat.not_succ_le_self _) hcard

end QuadraticSystem.System
end
end PrimeRankScope

section PulseScope
/-! Isolating two rows by a motion gives propagation of zero weights.
Four successive isolations provide a tangent supported on a radial square. -/
noncomputable section
namespace Pulse

open TwoTests QuadraticSystem

variable {E M K σ A : Type} [Field K] {J : E → M → K}

structure Pair (J : E → M → K) (i j : E) (u : M) : Prop where
  different : i ≠ j
  left : J i u ≠ 0
  right : J j u ≠ 0
  support : ∀ e, J e u ≠ 0 → e = i ∨ e = j

theorem Pair.flip {i j : E} {u : M} (h : Pair J i j u) : Pair J j i u :=
  ⟨h.different.symm, h.right, h.left, fun e he => (h.support e he).symm⟩

variable [Fintype E]
theorem balance {i j : E} {u : M} (h : Pair J i j u)
    {w : E → K} (hw : relation J w) :
    w i * J i u + w j * J j u = 0 := by
  classical
  have eq : (∑ e ∈ ({i,j} : Finset E), w e * J e u) = ∑ e, w e * J e u := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ hn
    have he : J e u = 0 := by
      by_contra hh
      exact hn (by simpa using h.support e hh)
    exact mul_eq_zero.mpr (Or.inr he)
  rw [hw u, Finset.sum_pair h.different] at eq
  exact eq

theorem propagate {i j : E} {u : M} (h : Pair J i j u)
    {w : E → K} (hw : relation J w) : w i = 0 ↔ w j = 0 := by
  have b := balance h hw
  constructor
  · intro e
    rw [e, zero_mul, zero_add] at b
    exact (mul_eq_zero.mp b).resolve_right h.right
  · intro e
    rw [e, zero_mul, add_zero] at b
    exact (mul_eq_zero.mp b).resolve_right h.left

variable [Fintype A] {S : System σ E A}
variable {x u v y z : σ → K} {i j k l : E} {w : E → K}

omit [Fintype E] in
lemma row_add (x : σ → K) (e : E) (u v : σ → K) :
    S.row x e (u+v) = S.row x e u + S.row x e v := by
  unfold System.row
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Pi.add_apply]
  ring

def factor (S : System σ E A) (x : σ → K) (w : E → K) (i : E) (u : σ → K) : K :=
  (w i * S.row x i u)⁻¹

omit [Fintype E] in
lemma nz (h : Pair (S.row x) i j u) (wi : w i ≠ 0) :
    factor S x w i u ≠ 0 :=
  inv_ne_zero (mul_ne_zero wi h.left)

lemma weighted [DecidableEq E] (h : Pair (S.row x) i j u)
    (hw : relation (S.row x) w) (wi : w i ≠ 0) (e : E) :
    w e * S.row x e (factor S x w i u • u) =
      (if e = i then 1 else 0) - (if e = j then 1 else 0) := by
  rw [S.row_scale, mul_left_comm]
  have a := mul_ne_zero wi h.left
  have b := eq_neg_of_add_eq_zero_left (balance h.flip hw)
  by_cases ei : e = i
  · subst e
    rw [if_pos rfl, if_neg h.different, sub_zero]
    exact inv_mul_cancel₀ a
  by_cases ej : e = j
  · subst e
    rw [if_neg ei, if_pos rfl, b, mul_neg, zero_sub]
    exact congrArg Neg.neg (inv_mul_cancel₀ a)
  have he : S.row x e u = 0 := by
    by_contra hx
    exact (h.support e hx).elim ei ej
  rw [he, mul_zero, mul_zero, if_neg ei, if_neg ej, sub_zero]

theorem square (h : Pair (S.row x) i j u) (q : Pair (S.row x) j k v)
    (r : Pair (S.row x) k l y) (p : Pair (S.row x) l i z)
    (hw : relation (S.row x) w) (wn : ∀ e, w e ≠ 0) :
    ∃ a b c d : K, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      tangent (S.row x) (a • u + b • v + c • y + d • z) := by
  classical
  refine ⟨_, _, _, _, nz h (wn i), nz q (wn j), nz r (wn k), nz p (wn l), ?_⟩
  intro e
  apply mul_left_cancel₀ (wn e)
  rw [mul_zero, row_add, row_add, row_add, mul_add, mul_add, mul_add,
      weighted h hw (wn i), weighted q hw (wn j), weighted r hw (wn k), weighted p hw (wn l)]
  ring
end Pulse
end
end PulseScope

section FlagMovesScope
/-! An edge of a quadrangulation and the four outward continuations
of its endpoints and side planes. All constructions are in the residue field. -/
noncomputable section
namespace FlagMoves
open QuadraticSystem TwoTests Pulse

variable {V K : Type} [Field K]
abbrev Coord (V : Type) := (V ⊕ V) × Fin 4
abbrev Motion (V K : Type) := Coord V → K
abbrev Flag (B : V → V → Prop) := {e : V × V // B e.1 e.2}

def sys (B : V → V → Prop) : System (Coord V) (Flag B) (Fin 4) where
  left e a := (Sum.inl e.val.1, a)
  right e a := (Sum.inr e.val.2, a)

def value (x : Motion V K) (p f : V) :=
  ∑ a : Fin 4, x (Sum.inl p,a) * x (Sum.inr f,a)

def exactFlags (B : V → V → Prop) (x : Motion V K) : Prop :=
  ∀ p f, value x p f = 0 ↔ B p f

variable [DecidableEq V]

def shiftLift (x : Motion V K) (i j : V ⊕ V) : Motion V K :=
  fun r => if r.1 = i then x (j,r.2) else 0

variable {B : V → V → Prop} {x : Motion V K}

lemma movePoint (e : Flag B) (p t : V) :
    (sys B).row x e (shiftLift x (.inl p) (.inl t)) =
    if e.val.1 = p then value x t e.val.2 else 0 := by
  by_cases h : e.val.1 = p
  · simp [System.row, sys, shiftLift, h, value, mul_comm]
  · simp [System.row, sys, shiftLift, h]

lemma movePlane (e : Flag B) (f t : V) :
    (sys B).row x e (shiftLift x (.inr f) (.inr t)) =
    if e.val.2 = f then value x e.val.1 t else 0 := by
  by_cases h : e.val.2 = f
  · simp [System.row, sys, shiftLift, h, value]
  · simp [System.row, sys, shiftLift, h]

def ptIsolates (B : V → V → Prop) (p p' f g : V) : Prop :=
  ∀ h, B p h → (¬ B p' h ↔ h = f ∨ h = g)
def plIsolates (B : V → V → Prop) (f f' p q : V) : Prop :=
  ∀ h, B h f → (¬ B h f' ↔ h = p ∨ h = q)

lemma pointPair (hx : exactFlags B x) (p p' f g : V) (hf : B p f)
    (hg : B p g) (hfg : f ≠ g) (test : ptIsolates B p p' f g) :
    Pair ((sys B).row x) ⟨(p,f),hf⟩ ⟨(p,g),hg⟩
      (shiftLift x (.inl p) (.inl p')) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun h => hfg (congrArg (fun e : Flag B => e.val.2) h)
  · rw [movePoint, if_pos (show p = p from rfl)]
    exact mt (hx p' f).mp ((test f hf).mpr (Or.inl rfl))
  · rw [movePoint, if_pos (show p = p from rfl)]
    exact mt (hx p' g).mp ((test g hg).mpr (Or.inr rfl))
  · rintro ⟨⟨a,b⟩,hab⟩ h
    rw [movePoint] at h
    change (if a = p then value x p' b else 0) ≠ 0 at h
    split at h
    · rename_i he
      subst a
      rcases (test b hab).mp (mt (hx p' b).mpr h) with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact False.elim (h rfl)

lemma planePair (hx : exactFlags B x) (f f' p q : V) (hp : B p f)
    (hq : B q f) (hpq : p ≠ q) (test : plIsolates B f f' p q) :
    Pair ((sys B).row x) ⟨(p,f),hp⟩ ⟨(q,f),hq⟩
      (shiftLift x (.inr f) (.inr f')) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun h => hpq (congrArg (fun e : Flag B => e.val.1) h)
  · rw [movePlane, if_pos (show f = f from rfl)]
    exact mt (hx p f').mp ((test p hp).mpr (Or.inl rfl))
  · rw [movePlane, if_pos (show f = f from rfl)]
    exact mt (hx q f').mp ((test q hq).mpr (Or.inr rfl))
  · rintro ⟨⟨a,b⟩,hab⟩ h
    rw [movePlane] at h
    change (if b = f then value x a f' else 0) ≠ 0 at h
    split at h
    · rename_i he
      subst b
      rcases (test a hab).mp (mt (hx a f').mpr h) with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact False.elim (h rfl)

structure Bar (B : V → V → Prop) where
  p : V
  q : V
  f : V
  g : V
  p' : V
  q' : V
  f' : V
  g' : V
  pf : B p f
  pg : B p g
  qf : B q f
  qg : B q g
  pq : p ≠ q
  fg : f ≠ g
  atP : ptIsolates B p p' f g
  atQ : ptIsolates B q q' f g
  atF : plIsolates B f f' p q
  atG : plIsolates B g g' p q

namespace Bar
variable (b : Bar B)

abbrev i : Flag B := ⟨(b.p,b.f),b.pf⟩
abbrev j : Flag B := ⟨(b.p,b.g),b.pg⟩
abbrev k : Flag B := ⟨(b.q,b.g),b.qg⟩
abbrev l : Flag B := ⟨(b.q,b.f),b.qf⟩

variable [Fintype (Flag B)] {w : Flag B → K}

theorem same (hx : exactFlags B x) (hw : relation ((sys B).row x) w) :
    (w b.i = 0 ↔ w b.j = 0) ∧ (w b.i = 0 ↔ w b.l = 0) ∧
      (w b.j = 0 ↔ w b.k = 0) := by
  exact ⟨propagate (pointPair hx _ _ _ _ b.pf b.pg b.fg b.atP) hw,
    propagate (planePair hx _ _ _ _ b.pf b.qf b.pq b.atF) hw,
    propagate (planePair hx _ _ _ _ b.pg b.qg b.pq b.atG) hw⟩

structure Moves (b : Bar B) (x u : Motion V K) : Prop where
  tang : tangent ((sys B).row x) u
  onPt : ∀ v, v ≠ b.p → v ≠ b.q → ∀ r, u (.inl v,r) = 0
  onPl : ∀ v, v ≠ b.f → v ≠ b.g → ∀ r, u (.inr v,r) = 0
  pc : ∃ a : K, a ≠ 0 ∧ ∀ r, u (.inl b.p,r) = a * x (.inl b.p',r)
  fc : ∃ d : K, d ≠ 0 ∧ ∀ r, u (.inr b.f,r) = d * x (.inr b.f',r)

theorem exists_motion (hx : exactFlags B x) (hw : relation ((sys B).row x) w)
    (wn : ∀ e, w e ≠ 0) : ∃ u, b.Moves x u := by
  obtain ⟨a,c,d,h,ha,_,_,hh,ht⟩ := Pulse.square
    (pointPair hx _ _ _ _ b.pf b.pg b.fg b.atP)
    (planePair hx _ _ _ _ b.pg b.qg b.pq b.atG)
    (pointPair hx _ _ _ _ b.qf b.qg b.fg b.atQ).flip
    (planePair hx _ _ _ _ b.pf b.qf b.pq b.atF).flip hw wn
  refine ⟨_, ht, ?_, ?_, ⟨a,ha,?_⟩, ⟨h,hh,?_⟩⟩
  · intro v vp vq r
    simp [shiftLift,vp,vq]
  · intro v vf vg r
    simp [shiftLift,vf,vg]
  · intro r
    simp [shiftLift,b.pq]
  · intro r
    simp [shiftLift,b.fg]
end Bar
end FlagMoves
end
end FlagMovesScope

section CrossScope
/-! Evaluate mixed pairings by the intersections of the two moving supports. -/
noncomputable section
namespace FlagMoves.Bar
open QuadraticSystem TwoTests

variable {V K : Type} [Field K] {B : V → V → Prop}
    {b c : Bar B} {x u v : Motion V K}

/-- A directed contact, from a moving endpoint to a moving plane. -/
def meets (b c : Bar B) (e : Flag B) : Prop :=
  (e.val.1 = b.p ∨ e.val.1 = b.q) ∧ (e.val.2 = c.f ∨ e.val.2 = c.g)

lemma vanish (hu : b.Moves x u) (hv : c.Moves x v)
    (e : Flag B) (he : ¬ b.meets c e) (r : Fin 4) :
    u (.inl e.val.1,r) * v (.inr e.val.2,r) = 0 := by
  classical
  by_cases h : e.val.1 = b.p ∨ e.val.1 = b.q
  · have g : ¬ (e.val.2 = c.f ∨ e.val.2 = c.g) := fun g => he ⟨h,g⟩
    rw [hv.onPl _ (fun a => g (Or.inl a)) (fun a => g (Or.inr a)), mul_zero]
  · rw [hu.onPt _ (fun a => h (Or.inl a)) (fun a => h (Or.inr a)), zero_mul]

lemma row_zero (hu : b.Moves x u) (hv : c.Moves x v)
    (e : Flag B) (h : ¬ b.meets c e) (g : ¬ c.meets b e) :
    (sys B).row u e v = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  change u (.inl e.val.1,r) * v (.inr e.val.2,r) +
    u (.inr e.val.2,r) * v (.inl e.val.1,r) = 0
  rw [vanish hu hv e h r, mul_comm, vanish hv hu e g r, zero_add]

/-- No contact in one direction and none, or precisely one, in the other. -/
def apart (b c : Bar B) : Prop := ∀ e, ¬ b.meets c e

structure Hit (b c : Bar B) : Prop where
  forward : b.apart c
  incidence : B c.p b.f
  backward : ∀ e, c.meets b e → e.val = (c.p,b.f)
  outside : ¬ B c.p' b.f'

variable [Fintype (Flag B)] {w : Flag B → K}

theorem miss (hu : b.Moves x u) (hv : c.Moves x v)
    (h : b.apart c) (g : c.apart b) :
    (sys B).second w u v = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  exact mul_eq_zero.mpr (Or.inr (row_zero hu hv e (h e) (g e)))

theorem hit (hx : exactFlags B x) (wn : ∀ e, w e ≠ 0)
    (hu : b.Moves x u) (hv : c.Moves x v) (h : b.Hit c) :
    (sys B).second w u v ≠ 0 := by
  classical
  let e : Flag B := ⟨(c.p,b.f),h.incidence⟩
  obtain ⟨d,hd,he⟩ := hu.fc
  obtain ⟨a,ha,hg⟩ := hv.pc
  have heq : (sys B).row u e v = (a*d)*value x c.p' b.f' := by
    unfold System.row value
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    change u (.inl c.p,r) * v (.inr b.f,r) + u (.inr b.f,r) * v (.inl c.p,r) = _
    have hz : u (.inl c.p,r) * v (.inr b.f,r) = 0 := vanish hu hv e (h.forward e) r
    rw [hz, he, hg]
    ring
  unfold System.second
  rw [Finset.sum_eq_single e]
  · rw [heq]
    exact mul_ne_zero (wn _) (mul_ne_zero (mul_ne_zero ha hd) (mt (hx _ _).mp h.outside))
  · intro f _ hf
    have hg' : ¬ c.meets b f := fun g => hf (Subtype.ext (h.backward f g))
    rw [row_zero hu hv f (h.forward _) hg', mul_zero]
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

end FlagMoves.Bar
end
end CrossScope

section GridBarsScope
/-! Index arithmetic for periodic square grids. -/
noncomputable section
namespace GridBars
open FlagMoves
variable {p q n : ℕ}

abbrev Node (p q : ℕ) := ZMod p × ZMod q

def near (u a : ZMod n) : Prop := u = a ∨ u = a+1

def B (x y : Node p q) : Prop := near x.1 y.1 ∧ near x.2 y.2

instance : DecidableRel (@B p q) := fun _ _ => by unfold B near; infer_instance

lemma one_ne (h : 3 ≤ n) (x : ZMod n) : x+1 ≠ x := by
  have h1 := ZMod.val_natCast_of_lt (n := n) (a := 1) (by omega)
  intro hx
  have e : (1 : ZMod n) = 0 := add_left_cancel (hx.trans (add_zero _).symm)
  rw [Nat.cast_one, e, ZMod.val_zero] at h1
  omega

lemma two_ne (h : 3 ≤ n) (x : ZMod n) : x+1+1 ≠ x := by
  have h2 := ZMod.val_natCast_of_lt (n := n) (a := 2) (by omega)
  intro hx
  have e : (1 : ZMod n)+1 = 0 := by linear_combination hx
  rw [show (2 : ℕ) = 1+1 from rfl, Nat.cast_add, Nat.cast_one, e, ZMod.val_zero] at h2
  omega

lemma three_ne (h : 4 ≤ n) (x : ZMod n) : x+1+1+1 ≠ x := by
  have h3 := ZMod.val_natCast_of_lt (n := n) (a := 3) (by omega)
  intro hx
  have e : (1 : ZMod n)+1+1 = 0 := by linear_combination hx
  rw [show (3 : ℕ) = 1+1+1 from rfl, Nat.cast_add, Nat.cast_add, Nat.cast_one,
    e, ZMod.val_zero] at h3
  omega

lemma back_ne (h : 3 ≤ n) (x : ZMod n) : x ≠ x-1 := by
  intro y
  exact one_ne h x (by linear_combination y)

lemma atStart (h : 3 ≤ n) (x i : ZMod n) (hi : near x i) :
    ¬ near (x-1) i ↔ i = x := by
  constructor
  · intro hn
    rcases hi with e|e
    · exact e.symm
    · exact False.elim (hn (Or.inl (by rw [e,add_sub_cancel_right])))
  · rintro rfl (e|e)
    · exact back_ne h i e.symm
    · exact two_ne h i (by linear_combination -e)

lemma atEnd (h : 3 ≤ n) (x i : ZMod n) (hi : near (x+1) i) :
    ¬ near (x+1+1) i ↔ i = x := by
  constructor
  · intro hn
    rcases hi with e|e
    · exact False.elim (hn (Or.inr (by rw [e])))
    · exact (add_right_cancel e).symm
  · rintro rfl (e|e)
    · exact two_ne h i e
    · exact one_ne h (i+1) e

lemma above (h : 3 ≤ n) (x i : ZMod n) (hi : near i x) :
    ¬ near i (x+1) ↔ i = x := by
  constructor
  · intro hn
    rcases hi with e|e
    · exact e
    · exact False.elim (hn (Or.inl e))
  · rintro rfl (e|e)
    · exact one_ne h i e.symm
    · exact two_ne h i e.symm

lemma below (h : 3 ≤ n) (x i : ZMod n) (hi : near i (x-1)) :
    ¬ near i (x-1-1) ↔ i = x := by
  constructor
  · intro hn
    rcases hi with e|e
    · exact False.elim (hn (Or.inr (by rw [sub_add_cancel, e])))
    · rwa [sub_add_cancel] at e
  · rintro rfl (e|e)
    · exact two_ne h i (by linear_combination e)
    · exact one_ne h i (by linear_combination e)

lemma ends {x i : ZMod n} (h : near x i) : i = x ∨ i = x-1 := by
  rcases h with rfl|h
  · exact Or.inl rfl
  · exact Or.inr (by rw [h, add_sub_cancel_right])

lemma forPts {i u t : ZMod p} {j : ZMod q}
    (cond : ∀ a, near u a → (¬ near t a ↔ a = i)) :
    ptIsolates B (u,j) (t,j) (i,j) (i,j-1) := by
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  change (¬ (near t a ∧ near j b) ↔ (a,b) = (i,j) ∨ (a,b) = (i,j-1))
  rw [and_iff_left hb, cond a ha, Prod.mk.injEq, Prod.mk.injEq]
  exact ⟨fun e => (ends hb).imp (And.intro e) (And.intro e), fun h => h.elim And.left And.left⟩

lemma forPts' {i : ZMod p} {j u t : ZMod q}
    (cond : ∀ b, near u b → (¬ near t b ↔ b = j)) :
    ptIsolates B (i,u) (i,t) (i,j) (i-1,j) := by
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  change (¬ (near i a ∧ near t b) ↔ (a,b) = (i,j) ∨ (a,b) = (i-1,j))
  rw [and_iff_right ha, cond b hb, Prod.mk.injEq, Prod.mk.injEq]
  exact ⟨fun e => (ends ha).imp (fun h => ⟨h,e⟩) (fun h => ⟨h,e⟩),
    fun h => h.elim And.right And.right⟩

lemma forPls {i : ZMod p} {j f t : ZMod q}
    (cond : ∀ b, near b f → (¬ near b t ↔ b = j)) :
    plIsolates B (i,f) (i,t) (i,j) (i+1,j) := by
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  change (¬ (near a i ∧ near b t) ↔ (a,b) = (i,j) ∨ (a,b) = (i+1,j))
  rw [and_iff_right ha, cond b hb, Prod.mk.injEq, Prod.mk.injEq]
  exact ⟨fun e => Or.imp (fun h => ⟨h,e⟩) (fun h => ⟨h,e⟩) ha,
    fun h => h.elim And.right And.right⟩

lemma forPls' {i f t : ZMod p} {j : ZMod q}
    (cond : ∀ a, near a f → (¬ near a t ↔ a = i)) :
    plIsolates B (f,j) (t,j) (i,j) (i,j+1) := by
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  change (¬ (near a t ∧ near b j) ↔ (a,b) = (i,j) ∨ (a,b) = (i,j+1))
  rw [and_iff_left hb, cond a ha, Prod.mk.injEq, Prod.mk.injEq]
  exact ⟨fun e => Or.imp (And.intro e) (And.intro e) hb, fun h => h.elim And.left And.left⟩

def horizontal (hp : 3 ≤ p) (hq : 3 ≤ q) (i : ZMod p) (j : ZMod q) :
    Bar (@B p q) where
  p := (i,j)
  q := (i+1,j)
  f := (i,j)
  g := (i,j-1)
  p' := (i-1,j)
  q' := (i+1+1,j)
  f' := (i,j+1)
  g' := (i,j-1-1)
  pf := ⟨Or.inl rfl,Or.inl rfl⟩
  pg := ⟨Or.inl rfl, Or.inr (sub_add_cancel j 1).symm⟩
  qf := ⟨Or.inr rfl,Or.inl rfl⟩
  qg := ⟨Or.inr rfl,Or.inr (sub_add_cancel j 1).symm⟩
  pq := fun e => one_ne hp i (congrArg Prod.fst e).symm
  fg := fun e => back_ne hq j (congrArg Prod.snd e)
  atP := forPts (atStart hp i)
  atQ := forPts (atEnd hp i)
  atF := forPls (above hq j)
  atG := forPls (below hq j)

def vertical (hp : 3 ≤ p) (hq : 3 ≤ q) (i : ZMod p) (j : ZMod q) :
    Bar (@B p q) where
  p := (i,j)
  q := (i,j+1)
  f := (i,j)
  g := (i-1,j)
  p' := (i,j-1)
  q' := (i,j+1+1)
  f' := (i+1,j)
  g' := (i-1-1,j)
  pf := ⟨Or.inl rfl,Or.inl rfl⟩
  pg := ⟨Or.inr (sub_add_cancel i 1).symm,Or.inl rfl⟩
  qf := ⟨Or.inl rfl,Or.inr rfl⟩
  qg := ⟨Or.inr (sub_add_cancel i 1).symm,Or.inr rfl⟩
  pq := fun e => one_ne hq j (congrArg Prod.snd e).symm
  fg := fun e => back_ne hp i (congrArg Prod.fst e)
  atP := forPts' (atStart hq j)
  atQ := forPts' (atEnd hq j)
  atF := forPls' (above hp i)
  atG := forPls' (below hp i)

end GridBars
end
end GridBarsScope

section GridSupportScope
/-! The zero pattern of a relation is constant on the whole flag graph. -/
noncomputable section
namespace GridBars

open FlagMoves TwoTests

variable {p q n : ℕ}

def anchor (i : ZMod p) (j : ZMod q) : Flag (@B p q) :=
  ⟨((i,j),(i,j)),Or.inl rfl,Or.inl rfl⟩

lemma cycle_iff (h : 3 ≤ n) (F : ZMod n → Prop)
    (step : ∀ x, F x ↔ F (x+1)) (x : ZMod n) : F x ↔ F 0 := by
  have : NeZero n := ⟨by omega⟩
  have aux (s : ℕ) : F (s : ZMod n) ↔ F 0 := by
    induction s with
    | zero => rw [Nat.cast_zero]
    | succ s ih =>
      rw [Nat.cast_succ]
      exact (step _).symm.trans ih
  simpa only [ZMod.natCast_zmod_val] using aux x.val

variable {K : Type} [Field K] [Fintype (Flag (@B p q))]
    {x : Motion (Node p q) K} {w : Flag (@B p q) → K}

lemma stepH (hp : 3 ≤ p) (hq : 3 ≤ q) (hx : exactFlags B x)
    (hw : relation ((sys B).row x) w) (i : ZMod p) (j : ZMod q) :
    w (anchor i j) = 0 ↔ w (anchor (i+1) j) = 0 := by
  have h : (horizontal hp hq i j).l = (vertical hp hq (i+1) j).j := by
    apply Subtype.ext
    simp only [horizontal, vertical, add_sub_cancel_right]
  have a := ((horizontal hp hq i j).same hx hw).2.1
  rw [h] at a
  exact a.trans ((vertical hp hq (i+1) j).same hx hw).1.symm

lemma stepV (hp : 3 ≤ p) (hq : 3 ≤ q) (hx : exactFlags B x)
    (hw : relation ((sys B).row x) w) (i : ZMod p) (j : ZMod q) :
    w (anchor i j) = 0 ↔ w (anchor i (j+1)) = 0 := by
  have h : (vertical hp hq i j).l = (horizontal hp hq i (j+1)).j := by
    apply Subtype.ext
    simp only [horizontal, vertical, add_sub_cancel_right]
  have a := ((vertical hp hq i j).same hx hw).2.1
  rw [h] at a
  exact a.trans ((horizontal hp hq i (j+1)).same hx hw).1.symm

theorem support (hp : 3 ≤ p) (hq : 3 ≤ q) (hx : exactFlags B x)
    (hw : relation ((sys B).row x) w) (e : Flag (@B p q)) :
    w e = 0 ↔ w (anchor 0 0) = 0 := by
  rcases e with ⟨⟨⟨u,v⟩,⟨i,j⟩⟩,he⟩
  have row := cycle_iff hp (fun a => w (anchor a v) = 0) (fun a => stepH hp hq hx hw a v) i
  have col := cycle_iff hq (fun b => w (anchor 0 b) = 0) (stepV hp hq hx hw 0) v
  refine Iff.trans ?_ (row.trans col)
  have a := (horizontal hp hq i v).same hx hw
  have hu : u = i ∨ u = i+1 := he.1
  have hv : j = v ∨ j = v-1 := ends he.2
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact Iff.rfl
  · exact a.1.symm
  · exact a.2.1.symm
  · exact (a.1.trans a.2.2).symm

end GridBars
end
end GridSupportScope

section GridContactScope
/-! Contacts of two groups of moving edges. The projections let the same
argument work in either orientation of the rectangular grid. -/
noncomputable section
namespace GridBars
open FlagMoves

variable {V : Type} {n p q : ℕ} {R : V → V → Prop}

lemma excludes_next (h : 3 ≤ n) (a : ZMod n) : ¬ near a (a+1) :=
  fun e => e.elim (one_ne h a).symm (two_ne h a).symm

lemma sees_above (h : 4 ≤ n) (a : ZMod n) {x y : ZMod n}
    (hx : x = a+1 ∨ x = a+1+1) (hy : y = a ∨ y = a-1) (e : near x y) :
    x = a+1 ∧ y = a := by
  have h' : 3 ≤ n := by omega
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact ⟨rfl,rfl⟩
  · rcases e with e|e
    · exact False.elim (two_ne h' a (by linear_combination e))
    · rw [sub_add_cancel] at e
      exact False.elim (one_ne h' a e)
  · exact False.elim (e.elim (two_ne h' y) (one_ne h' (y+1)))
  · rcases e with e|e
    · exact False.elim (three_ne h a (by linear_combination e))
    · rw [sub_add_cancel] at e
      exact False.elim (two_ne h' a e)

/-- Positions of a lower edge and a transverse edge one level above it. -/
structure Levels (b c : Bar R) (Y : V → ZMod n) (a : ZMod n) : Prop where
  size : 4 ≤ n
  respects : ∀ x y, R x y → near (Y x) (Y y)
  low_p : Y b.p = a
  low_q : Y b.q = a
  low_f : Y b.f = a
  low_g : Y b.g = a-1
  high_p : Y c.p = a+1
  high_q : Y c.q = a+1+1
  high_f : Y c.f = a+1
  high_g : Y c.g = a+1
  bare_p : Y c.p' = a
  bare_f : Y b.f' = a+1

namespace Levels
variable {b c : Bar R} {Y : V → ZMod n} {a : ZMod n}

theorem forward (h : Levels b c Y a) : b.apart c := by
  rintro e ⟨hp,hf⟩
  have u : Y e.val.1 = a :=
    hp.elim (fun g => (congrArg Y g).trans h.low_p) (fun g => (congrArg Y g).trans h.low_q)
  have v : Y e.val.2 = a+1 :=
    hf.elim (fun g => (congrArg Y g).trans h.high_f) (fun g => (congrArg Y g).trans h.high_g)
  have z := h.respects _ _ e.property
  rw [u,v] at z
  exact excludes_next (Nat.le_trans (by decide) h.size) a z

theorem reverse (h : Levels b c Y a) (e : Flag R) (g : c.meets b e) :
    e.val = (c.p,b.f) := by
  obtain ⟨hp,hf⟩ := g
  have u : Y e.val.1 = a+1 ∨ Y e.val.1 = a+1+1 :=
    hp.imp (fun t => (congrArg Y t).trans h.high_p) (fun t => (congrArg Y t).trans h.high_q)
  have v : Y e.val.2 = a ∨ Y e.val.2 = a-1 :=
    hf.imp (fun t => (congrArg Y t).trans h.low_f) (fun t => (congrArg Y t).trans h.low_g)
  obtain ⟨hu,hv⟩ := sees_above h.size a u v (h.respects _ _ e.property)
  have hk : 3 ≤ n := Nat.le_trans (by decide) h.size
  apply Prod.ext
  · exact hp.resolve_right (fun t =>
      one_ne hk (a+1) (h.high_q.symm.trans ((congrArg Y t.symm).trans hu)))
  · exact hf.resolve_right (fun t =>
      back_ne hk a (hv.symm.trans ((congrArg Y t).trans h.low_g)))

theorem contact (h : Levels b c Y a) (he : R c.p b.f) : b.Hit c := by
  refine ⟨h.forward, he, h.reverse, ?_⟩
  intro g
  have z := h.respects _ _ g
  rw [h.bare_p, h.bare_f] at z
  exact excludes_next (Nat.le_trans (by decide) h.size) a z

theorem none (h : Levels b c Y a) (he : ¬R c.p b.f) : c.apart b := by
  intro e g
  have equals := h.reverse e g
  have h' := e.property
  rw [equals] at h'
  exact he h'
end Levels

lemma aboveH (hp : 3 ≤ p) (hq : 3 ≤ q) (h : 4 ≤ q)
    (i k : ZMod p) (j : ZMod q) :
    Levels (horizontal hp hq i j) (vertical hp hq k (j+1)) Prod.snd j :=
  ⟨h, fun _ _ e => e.2, rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl, add_sub_cancel_right _ _,rfl⟩

lemma aboveV (hp : 3 ≤ p) (hq : 3 ≤ q) (h : 4 ≤ p)
    (j l : ZMod q) (i : ZMod p) :
    Levels (vertical hp hq i j) (horizontal hp hq (i+1) l) Prod.fst i :=
  ⟨h, fun _ _ e => e.1, rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl, add_sub_cancel_right _ _,rfl⟩

structure Test (R : V → V → Prop) where
  b₀ : Bar R
  b₁ : Bar R
  c₀ : Bar R
  c₁ : Bar R
  left : b₀.Hit c₀
  forward : b₁.apart c₀
  backward : c₀.apart b₁
  right : b₁.Hit c₁

def patternH (hp : 3 ≤ p) (hq : 3 ≤ q) (h : 4 ≤ q)
    (i : ZMod p) (j : ZMod q) : Test (@B p q) where
  b₀ := horizontal hp hq i j
  b₁ := horizontal hp hq (i+1) j
  c₀ := vertical hp hq i (j+1)
  c₁ := vertical hp hq (i+1) (j+1)
  left := (aboveH hp hq h i i j).contact ⟨Or.inl rfl,Or.inr rfl⟩
  forward := (aboveH hp hq h (i+1) i j).forward
  backward := (aboveH hp hq h (i+1) i j).none (fun g => excludes_next hp i g.1)
  right := (aboveH hp hq h (i+1) (i+1) j).contact ⟨Or.inl rfl,Or.inr rfl⟩

def patternV (hp : 3 ≤ p) (hq : 3 ≤ q) (h : 4 ≤ p)
    (i : ZMod p) (j : ZMod q) : Test (@B p q) where
  b₀ := vertical hp hq i j
  b₁ := vertical hp hq i (j+1)
  c₀ := horizontal hp hq (i+1) j
  c₁ := horizontal hp hq (i+1) (j+1)
  left := (aboveV hp hq h j j i).contact ⟨Or.inr rfl,Or.inl rfl⟩
  forward := (aboveV hp hq h (j+1) j i).forward
  backward := (aboveV hp hq h (j+1) j i).none (fun g => excludes_next hq j g.2)
  right := (aboveV hp hq h (j+1) (j+1) i).contact ⟨Or.inr rfl,Or.inl rfl⟩

end GridBars
end
end GridContactScope

section GridGenericScope
/-! No component of the rectangular incidence locus meeting the
nonincidence open is generically dependent, except possibly three by three. -/
noncomputable section
namespace GridBars

open FlagMoves QuadraticSystem QuadraticSystem.System TwoTests

variable {V K : Type} [Field K] {R : V → V → Prop}
    [Fintype V] [DecidableEq V] [Fintype (Flag R)]

lemma Test.no_relation (T : Test R)
    (P : Ideal (Ambient (Coord V) K)) [P.IsPrime] (hP : P ∈ ((sys R).ideal K).minimalPrimes)
    (hx : exactFlags R (generic P)) (i : Flag R)
    (spread : ∀ c, relation ((sys R).row (generic P)) c → ∀ e, c e = 0 ↔ c i = 0)
    (w : Flag R → P.ResidueField) (hw : relation ((sys R).row (generic P)) w) :
    ∀ e, w e = 0 := by
  intro e
  by_contra hn
  have wn (f : Flag R) : w f ≠ 0 := fun hz => hn ((spread _ hw e).mpr ((spread _ hw f).mp hz))
  obtain ⟨u,hu⟩ := T.b₀.exists_motion hx hw wn
  obtain ⟨v,hv⟩ := T.b₁.exists_motion hx hw wn
  obtain ⟨s,hs⟩ := T.c₀.exists_motion hx hw wn
  obtain ⟨t,ht⟩ := T.c₁.exists_motion hx hw wn
  exact (sys R).no_mixed P hP i w (fun c hc h f => (spread c hc f).mpr h) hw
    u v s t hu.tang hv.tang hs.tang ht.tang
    (Bar.hit hx wn hu hs T.left) (Bar.miss hv hs T.forward T.backward)
    (Bar.hit hx wn hv ht T.right)

variable {p q : ℕ}

instance flagFintype [NeZero p] [NeZero q] : Fintype (Flag (@B p q)) := by
  letI : DecidablePred (fun e : Node p q × Node p q => B e.1 e.2) :=
    fun _ => by unfold B near; infer_instance
  exact Subtype.fintype _

/-- The Jacobian has full row rank over the function field of every
component with the required incidence pattern, in either orientation. -/
theorem generic_independence [NeZero p] [NeZero q]
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hs : ¬(p = 3 ∧ q = 3))
    (P : Ideal (Ambient (Coord (Node p q)) K)) [P.IsPrime]
    (hP : P ∈ ((sys (@B p q)).ideal K).minimalPrimes)
    (hx : exactFlags B (generic P))
    (w : Flag (@B p q) → P.ResidueField)
    (hw : relation ((sys B).row (generic P)) w) : ∀ e, w e = 0 := by
  have ht : Nonempty (Test (@B p q)) := by
    by_cases h : 4 ≤ q
    · exact ⟨patternH hp hq h 0 0⟩
    · exact ⟨patternV hp hq (by omega) 0 0⟩
  obtain ⟨T⟩ := ht
  exact T.no_relation P hP hx (anchor 0 0) (fun _ h => support hp hq hx h) w hw

end GridBars
end
end GridGenericScope

section ExtendedScope
namespace LegendreMap
/-- Full row rank on all nonexceptional components with exact incidences.
Finite prime-label classification of the universal failure property. -/
theorem components :
(∀ {K : Type} [Field K] {p q : ℕ} [NeZero p] [NeZero q],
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
      (FaceAtlas.regularPolys (Shape.cell S))))
    := by
  constructor
  · intro K _ p q _ _ hp hq hs P _ hP hx w hw
    exact GridBars.generic_independence hp hq hs P hP hx w hw
  · intro V F J _ _ _ S
    exact FaceAtlas.classify S
end LegendreMap
end ExtendedScope

section InsertionScope
/-! Families with fixed mandatory parameters and fresh variables for insertions.
Component labels and the first color depend only on the mandatory data.
A cover of that color has a witness whose size is independent of the number
of new parameters or new inequations. -/
noncomputable section
namespace Insertion
open MvPolynomial PrimeLabels

variable {σ τ ι : Type}

abbrev Guard (σ τ : Type) := MvPolynomial τ (Pol σ)

def reduce (x : σ → ℝ) (f : Guard σ τ) : MvPolynomial τ ℝ :=
  MvPolynomial.map (aeval x : Pol σ →ₐ[ℚ] ℝ).toRingHom f

def coefficients (T : ι → Guard σ τ) (i : ι) : Set (Pol σ) :=
  Set.range (fun d => (T i).coeff d)

def valid (T : ι → Guard σ τ) (x : σ → ℝ) (y : τ → ℝ) : Prop :=
  ∀ i, eval y (reduce x (T i)) ≠ 0

lemma detected (x : σ → ℝ) (T : ι → Guard σ τ) :
    passes (coefficients T) x ↔ ∀ i, reduce x (T i) ≠ 0 := by
  constructor
  · intro h i
    obtain ⟨_, ⟨d,rfl⟩, hd⟩ := h i
    apply MvPolynomial.ne_zero_iff.mpr
    refine ⟨d, ?_⟩
    rw [reduce, coeff_map]
    exact hd
  · intro h i
    obtain ⟨d,hd⟩ := MvPolynomial.ne_zero_iff.mp (h i)
    rw [reduce, coeff_map] at hd
    exact ⟨(T i).coeff d, ⟨d,rfl⟩,hd⟩

theorem fresh [Fintype ι] (T : ι → Guard σ τ) (x : σ → ℝ) :
    (∃ y, valid T x y) ↔ passes (coefficients T) x := by
  rw [detected]
  constructor
  · rintro ⟨y, hy⟩ i hz
    exact hy i (by rw [hz, map_zero])
  · intro hn
    have h : (∏ i, reduce x (T i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
    by_contra hy
    apply h
    apply MvPolynomial.funext
    intro y
    rw [map_prod,map_zero]
    by_contra e
    exact hy ⟨y,fun i => Finset.prod_ne_zero_iff.mp e i (Finset.mem_univ _)⟩

def firstColor (A : Set (σ → ℝ)) (G : Set (Pol σ)) : Set (Ideal (Pol σ)) :=
  {P | P ∈ labels A ∧ freeLabel G P}

theorem first_finite [Finite σ] (A : Set (σ → ℝ)) (G : Set (Pol σ)) :
    (firstColor A G).Finite :=
  (PrimeLabels.finite A).subset (fun _ h => h.1)

/-- Only the chosen surviving label needs to be protected from all guards.
A bounded subfamily suffices to rule out the full-rank labels. -/
def cover (A : Set (σ → ℝ)) (H : ι → Set (Pol σ)) (G : Set (Pol σ)) : Prop :=
  (∃ P ∈ labels A, survives H P ∧ ¬ freeLabel G P) ∧
    ∃ s : Finset ι, s.card ≤ (firstColor A G).ncard ∧
     ∀ P ∈ firstColor A G, ∃ i ∈ s, ∀ f ∈ H i, f ∈ P

theorem shorten [Finite σ] (A : Set (σ → ℝ)) (H : ι → Set (Pol σ)) (G : Set (Pol σ)) :
    pattern A H G ↔ cover A H G := by
  classical
  constructor
  · rintro ⟨hL,ht⟩
    let : Fintype (firstColor A G) := (first_finite A G).fintype
    choose pick good using fun P : firstColor A G => ht _ P.property.1 P.property.2
    refine ⟨hL, Finset.univ.image pick, ?_, ?_⟩
    · exact Finset.card_image_le.trans (by rw [Finset.card_univ, Set.fintypeCard_eq_ncard])
    · intro P hp
      let Q : firstColor A G := ⟨P,hp⟩
      exact ⟨pick Q, Finset.mem_image.mpr ⟨Q,Finset.mem_univ _,rfl⟩, good Q⟩
  · rintro ⟨hL,s,_,hs⟩
    refine ⟨hL, ?_⟩
    intro P hp hf
    obtain ⟨i,_,hi⟩ := hs P ⟨hp,hf⟩
    exact ⟨i,hi⟩

/-- The extension has a real point and every real point is deficient
exactly for the indicated finite patterns of excluded labels. -/
theorem classify [Finite σ] [Fintype ι]
    (A : Set (σ → ℝ)) (T : ι → Guard σ τ) (G : Set (Pol σ)) :
    ((∃ x ∈ A, ∃ y, valid T x y) ∧
      ∀ x ∈ A, ∀ y, valid T x y → ∀ g ∈ G, aeval x g = 0) ↔
      cover A (coefficients T) G := by
  rw [← shorten, ← rule]
  constructor
  · rintro ⟨⟨x,hx,y,hy⟩,hu⟩
    refine ⟨⟨x,hx,(fresh T x).mp ⟨y,hy⟩⟩, ?_⟩
    rintro ⟨z,hz,h,g,hg,hg'⟩
    obtain ⟨v,hv⟩ := (fresh T z).mpr h
    exact hg' (hu z hz v hv g hg)
  · rintro ⟨⟨x,hx,h⟩,hu⟩
    refine ⟨⟨x,hx,(fresh T x).mpr h⟩, ?_⟩
    intro z hz y hy g hg
    by_contra ne
    exact hu ⟨z,hz,(fresh T z).mp ⟨y,hy⟩,g,hg,ne⟩

end Insertion
end
end InsertionScope

section AtlasFamilyScope
/-! A single catalogue of prime labels covers arbitrarily large triangular
extensions. Only the nontriangular rows are fixed. The new vertices occur
in the guard polynomials, never in the equations or the color tests. -/
noncomputable section
namespace AtlasFamily
open Shape PrimeLabels FaceAtlas Insertion MvPolynomial

variable {V W F J : Type}

def includeOld (q : Quad V) : Quad (V ⊕ W) :=
  (.inl q.1, .inl q.2.1, .inl q.2.2.1, .inl q.2.2.2)

def extendsRows (D : J → Quad V) (S : Table (V ⊕ W) F J) : Prop :=
  ∀ j, cell S j = includeOld (D j)

def config (x : Coord V → ℝ) (y : Coord W → ℝ) : V ⊕ W → Pt ℝ :=
  Sum.elim (points x) (points y)

def lettersAll (u : V ⊕ W) (k : Fin 3) : Guard (Coord V) (Coord W) :=
  Sum.elim (fun v => C (X (v,k))) (fun w => X (w,k)) u

def checks (S : Table (V ⊕ W) F J) (q : {q // test S q}) :
    Guard (Coord V) (Coord W) := vol lettersAll q.val

variable (x : Coord V → ℝ) (y : Coord W → ℝ)

lemma eval_letter (v : V ⊕ W) (k : Fin 3) :
    eval y (reduce x (lettersAll v k)) = config x y v k := by
  cases v <;> simp [reduce,lettersAll,config,points]

lemma evaluated (S : Table (V ⊕ W) F J) (q : {q // test S q}) :
    eval y (reduce x (checks S q)) = vol (config x y) q.val := by
  have h := eval_letter x y
  unfold reduce at h
  simp only [checks, vol, tr, reduce, Pi.sub_apply, map_add, map_sub, map_mul,h]

variable {D : J → Quad V} {S : Table (V ⊕ W) F J}

lemma guarded (hs : extendsRows D S) :
    Realizes S (config x y) ↔ x ∈ base D ∧ valid (checks S) x y := by
  have h (j : J) : cell S j = includeOld (D j) := hs j
  constructor
  · rintro ⟨fit,guard⟩
    refine ⟨?_,fun q => by rw [evaluated]; exact guard q.val q.property⟩
    intro j
    have e := fit j
    change ∃ s t : ℝ, ∀ k, config x y (cell S j).2.2.2 k =
      (1-s-t)*config x y (cell S j).1 k + s*config x y (cell S j).2.1 k +
        t*config x y (cell S j).2.2.1 k at e
    rw [h] at e
    exact e
  · rintro ⟨fit,guard⟩
    constructor
    · intro j
      change ∃ s t : ℝ, ∀ k, config x y (cell S j).2.2.2 k =
        (1-s-t)*config x y (cell S j).1 k + s*config x y (cell S j).2.1 k +
          t*config x y (cell S j).2.2.1 k
      rw [h]
      exact fit j
    · intro q hq
      exact (evaluated x y S ⟨q,hq⟩) ▸ guard ⟨q,hq⟩

def liftCol (p : Coord V) : Coord (V ⊕ W) := (.inl p.1,p.2)

lemma diff_lift (p : Coord V) (q : Quad V) :
    diff (config x y) (unitMove (liftCol p)) (includeOld q) =
      diff (points x) (unitMove p) q := by
  have hu (a : V) : (unitMove (liftCol p) (.inl a : V ⊕ W) : Pt ℝ) = unitMove p a := by
    funext l
    have eq : ((.inl a : V ⊕ W),l) = liftCol p ↔ (a,l) = p := by
      rcases p with ⟨v,k⟩
      simp only [liftCol, Prod.mk.injEq, Sum.inl.injEq]
    unfold unitMove
    by_cases h : (a,l) = p
    · rw [if_pos (eq.mpr h), if_pos h]
    · rw [if_neg (mt eq.mp h), if_neg h]
  simp [diff, includeOld, hu, config]

lemma diff_new (w : W) (k : Fin 3) (q : Quad V) :
    diff (config x y) (unitMove (.inr w,k)) (includeOld q) = 0 := by
  simp [diff, tr, Pi.sub_apply, includeOld, unitMove]

variable [Fintype J] [DecidableEq J]

lemma old_columns (hs : extendsRows D S) (cols : J → Coord V) :
    minor S (config x y) (liftCol ∘ cols) = aeval x (rows D cols) := by
  unfold minor rows
  rw [AlgHom.map_det]
  apply congrArg Matrix.det
  ext j k
  change diff (config x y) (unitMove (liftCol (cols k))) (cell S j) =
    aeval x (diff letters (unitMove (cols k)) (D j) : RingFor V)
  rw [hs j, diff_lift, eval_entry]

lemma full (hs : extendsRows D S) :
    Legendre S (config x y) ↔ ∃ g ∈ regularPolys D, aeval x g ≠ 0 := by
  constructor
  · rintro ⟨cols,h⟩
    have lift (k : J) : ∃ p : Coord V, liftCol p = cols k := by
      rcases hcol : cols k with ⟨(v|w),a⟩
      · exact ⟨(v,a),rfl⟩
      · exfalso
        apply h
        unfold minor
        apply Matrix.det_eq_zero_of_column_eq_zero k
        intro j
        change diff (config x y) (unitMove (cols k)) (cell S j) = 0
        rw [hcol, hs j, diff_new]
    choose c hc using lift
    have he : liftCol ∘ c = cols := funext hc
    rw [← he, old_columns x y hs] at h
    exact ⟨rows D c,⟨c,rfl⟩,h⟩
  · rintro ⟨_,⟨cols,rfl⟩,h⟩
    exact ⟨liftCol ∘ cols, by rwa [old_columns x y hs]⟩

lemma all_configs (z : V ⊕ W → Pt ℝ) : ∃ a b, z = config a b :=
  ⟨fun p => z (.inl p.1) p.2, fun p => z (.inr p.1) p.2,
    funext (fun v => by cases v <;> rfl)⟩

/-- Classify the full family with prescribed nontriangular rows.
Neither the label set nor the bound on the number of excluding tests
depends on the size or combinatorics of the triangular extension. -/
theorem classify [Fintype V] [Fintype W] (hs : extendsRows D S) :
    ((∃ z, Realizes S z) ∧ ∀ z, Realizes S z → ¬ Legendre S z) ↔
      cover (base D) (coefficients (checks S)) (regularPolys D) := by
  classical
  rw [← Insertion.classify]
  constructor
  · rintro ⟨⟨z,hz⟩,hu⟩
    obtain ⟨a,b,rfl⟩ := all_configs z
    have h := (guarded a b hs).mp hz
    refine ⟨⟨a,h.1,b,h.2⟩, ?_⟩
    intro x hx y hy g hg
    by_contra hn
    exact hu _ ((guarded x y hs).mpr ⟨hx,hy⟩) ((full x y hs).mpr ⟨g,hg,hn⟩)
  · rintro ⟨⟨a,ha,b,hb⟩,hu⟩
    refine ⟨⟨_,(guarded a b hs).mpr ⟨ha,hb⟩⟩, ?_⟩
    intro z hz hr
    obtain ⟨x,y,rfl⟩ := all_configs z
    have h := (guarded x y hs).mp hz
    obtain ⟨g,hg,hn⟩ := (full x y hs).mp hr
    exact hn (hu x h.1 y h.2 g hg)

end AtlasFamily
end
end AtlasFamilyScope

section FaceRankScope
/-! Connect the signed-volume minor criterion to the numerical rank of
the full matrix of the first variations, including the empty matrix. -/
noncomputable section
namespace FaceRank
open Shape

variable {J T : Type} [Fintype J] [DecidableEq J] [Fintype T]

theorem maximal (A : Matrix J T ℝ) :
    A.rank = Fintype.card J ↔ ∃ cols : J → T, (A.submatrix id cols).det ≠ 0 := by
  classical
  constructor
  · intro ha
    obtain ⟨U,f,fi,hs,hl⟩ := exists_linearIndependent' ℝ A.col
    let _ : Fintype U := Fintype.ofInjective f fi
    have hc : Fintype.card J = Fintype.card U := by
      rw [← ha, ← Matrix.finrank_span_range_col, ← hs, finrank_span_eq_card hl]
    let e := Fintype.equivOfCardEq hc
    refine ⟨f ∘ e, ?_⟩
    have hi : LinearIndependent ℝ (A.submatrix id (f ∘ e)).col := hl.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hi)).ne_zero
  · rintro ⟨cols,h⟩
    have hle := A.rank_submatrix_le id cols
    rw [Matrix.rank_of_det_ne_zero h] at hle
    exact le_antisymm A.rank_le_card_height hle

variable {V F : Type}

def jacobian (S : Table V F J) (z : V → Pt ℝ) : Matrix J (Coord V) ℝ :=
  Matrix.of fun j p => diff z (unitMove p) (cell S j)

omit [Fintype J] [DecidableEq J] in
/-- Each matrix entry is the actual first coefficient of the local
coplanarity determinant when the selected coordinate is increased by t. -/
lemma variation (S : Table V F J) (z : V → Pt ℝ) (j : J) (p : Coord V) (t : ℝ) :
    vol (z + t • unitMove p) (cell S j) =
      vol z (cell S j) + t * jacobian S z j p +
      t^2 * diff (unitMove p) z (cell S j) + t^3 * vol (unitMove p) (cell S j) := by
  simp only [jacobian, Matrix.of_apply, vol, diff, tr, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  ring

theorem rank [Fintype V] (S : Table V F J) (z : V → Pt ℝ) :
    Legendre S z ↔ (jacobian S z).rank = Fintype.card J := by
  rw [maximal]
  rfl

theorem deficient [Fintype V] (S : Table V F J) (z : V → Pt ℝ) :
    ¬ Legendre S z ↔ (jacobian S z).rank < Fintype.card J := by
  rw [rank]
  exact (lt_iff_le_and_ne.trans (and_iff_right (jacobian S z).rank_le_card_height)).symm

end FaceRank
end
end FaceRankScope

section MapGeometryScope
/-! Literal affine incidence and nondegeneracy at an arbitrary face table.
The combinatorial hypotheses follow from simple faces, no overlap and a
vertex in every link on a connected closed surface of positive genus. -/
noncomputable section
namespace MapGeometry
open Shape

variable {V F J : Type}

def triple (S : Table V F J) (f : F) (a b c : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ onFace S f a ∧ onFace S f b ∧ onFace S f c

structure MapData (S : Table V F J) : Prop where
  anchors : ∀ f, triple S f (S.a f) (S.b f) (S.c f)
  attached : ∀ v, ∃ f, onFace S f v
  outside : ∀ f, ∃ v, ¬onFace S f v
  separate : ∀ f g, f ≠ g → ∃ v, onFace S f v ∧ ¬onFace S g v

def plane (z : V → Pt ℝ) (a b c : V) : Set (Pt ℝ) :=
  {u | tr (z b - z a) (z c - z a) (u - z a) = 0}

def anchored (S : Table V F J) (z : V → Pt ℝ) (f : F) : Set (Pt ℝ) :=
  plane z (S.a f) (S.b f) (S.c f)

def fits (S : Table V F J) (z : V → Pt ℝ) : Prop :=
  ∀ f v, onFace S f v → ∃ a b : ℝ, ∀ k, z v k = (1-a-b) * z (S.a f) k +
    a * z (S.b f) k + b * z (S.c f) k

structure B (S : Table V F J) (z : V → Pt ℝ) : Prop where
  points : Function.Injective z
  faces : Function.Injective (anchored S z)
  coplanar : fits S z
  noncollinear : ∀ f a b c, triple S f a b c → ∃ u, u ∉ plane z a b c
  incidences : ∀ f a b c, triple S f a b c → ∀ v, z v ∈ plane z a b c ↔ onFace S f v

variable {S : Table V F J} {z : V → Pt ℝ}

lemma fitted (hz : Realizes S z) : fits S z := by
  rintro f v (h|h|h|⟨j,rfl,rfl⟩)
  · exact ⟨0,0,by intro k; simp [h]⟩
  · exact ⟨1,0,by intro k; simp [h]⟩
  · exact ⟨0,1,by intro k; simp [h]⟩
  · exact hz.1 j

lemma two_directions (u v : Pt ℝ) (a b c d e f : ℝ) :
    tr (a • u + b • v) (c • u + d • v) (e • u + f • v) = 0 := by
  simp only [tr, Pi.add_apply, Pi.smul_apply,smul_eq_mul]
  ring

lemma same_plane (hf : fits S z) (f : F) (a b c v : V)
    (ha : onFace S f a) (hb : onFace S f b) (hc : onFace S f c) (hv : onFace S f v) :
    z v ∈ plane z a b c := by
  let U := z (S.b f) - z (S.a f)
  let W := z (S.c f) - z (S.a f)
  obtain ⟨i,j,hi⟩ := hf f a ha
  have rep (x : V) (hx : onFace S f x) : ∃ p q : ℝ, z x - z a = p • U + q • W := by
    obtain ⟨r,s,hr⟩ := hf f x hx
    refine ⟨r-i,s-j,?_⟩
    ext k
    simp only [U,W, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    rw [hr,hi]
    ring
  obtain ⟨a₁,a₂,he⟩ := rep b hb
  obtain ⟨b₁,b₂,hg⟩ := rep c hc
  obtain ⟨c₁,c₂,hh⟩ := rep v hv
  change tr (z b-z a) (z c-z a) (z v-z a) = 0
  rw [he,hg,hh,two_directions]

lemma exact_at (hz : Realizes S z) (f : F) (a b c : V) (ht : triple S f a b c) (v : V) :
    z v ∈ plane z a b c ↔ onFace S f v := by
  obtain ⟨hab,hac,hbc,ha,hb,hc⟩ := ht
  refine ⟨?_, same_plane (fitted hz) f a b c v ha hb hc⟩
  intro e
  by_contra h
  exact hz.2 (a,b,c,v) ⟨hab,hac,hbc,f,ha,hb,hc,h⟩ e

lemma third (hm : MapData S) (f : F) {u v : V} (hne : u ≠ v) (hu : onFace S f u)
    (hv : onFace S f v) : ∃ w, triple S f u v w := by
  obtain ⟨hab,hac,hbc,ha,hb,hc⟩ := hm.anchors f
  by_cases h : u ≠ S.a f ∧ v ≠ S.a f
  · exact ⟨S.a f,hne,h.1,h.2,hu,hv,ha⟩
  by_cases g : u ≠ S.b f ∧ v ≠ S.b f
  · exact ⟨S.b f,hne,g.1,g.2,hu,hv,hb⟩
  exact ⟨S.c f,hne,by grind,by grind,hu,hv,hc⟩

theorem literal (hm : MapData S) : Realizes S z ↔ B S z := by
  constructor
  · intro hz
    have label (f : F) (u : V) : z u ∈ anchored S z f ↔ onFace S f u :=
      exact_at hz f _ _ _ (hm.anchors f) u
    refine ⟨?_,?_,fitted hz,?_,exact_at hz⟩
    · intro u v e
      by_contra h
      obtain ⟨f,hu⟩ := hm.attached u
      have hv : onFace S f v := (label f v).mp (e ▸ (label f u).mpr hu)
      obtain ⟨w,ht⟩ := third hm f h hu hv
      obtain ⟨p,hp⟩ := hm.outside f
      apply hp
      apply (exact_at hz f u v w ht p).mp
      change tr (z v - z u) (z w - z u) (z p - z u) = 0
      rw [e]
      simp [tr]
    · intro f g e
      by_contra h
      obtain ⟨v,hv,hn⟩ := hm.separate _ _ h
      exact hn ((label g v).mp (e ▸ (label f v).mpr hv))
    · intro f a b c ht
      obtain ⟨p,hp⟩ := hm.outside f
      exact ⟨z p,mt (exact_at hz f a b c ht p).mp hp⟩
  · intro hb
    constructor
    · intro j
      exact hb.coplanar _ _ (Or.inr (Or.inr (Or.inr ⟨j,rfl,rfl⟩)))
    · rintro ⟨a,b,c,v⟩ ⟨hab,hac,hbc,f,ha,hb',hc,hv⟩
      exact mt (hb.incidences f a b c ⟨hab,hac,hbc,ha,hb',hc⟩ v).mp hv

end MapGeometry
end
end MapGeometryScope

section PeelScope
/-! Safe vertex deletions. The terminal set is independent of the order,
and every equilibrium weight is carried on its induced graph. -/
namespace Peel

variable {V : Type} [DecidableEq V]

structure Rule (V : Type) where
  safe : Finset V → V → Prop
  hereditary : ∀ {s t v}, t ⊆ s → safe s v → safe t v

namespace Rule
variable (R : Rule V)

def step (s t : Finset V) : Prop := ∃ v ∈ s, R.safe s v ∧ t = s.erase v

def fixed (s : Finset V) : Prop := ∀ v ∈ s, ¬ R.safe s v

def reaches (s t : Finset V) : Prop := Relation.ReflTransGen R.step s t

theorem terminal (s : Finset V) : ∃ t, R.reaches s t ∧ R.fixed t := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : R.fixed s
    · exact ⟨s, Relation.ReflTransGen.refl, h⟩
    unfold fixed at h
    push Not at h
    obtain ⟨v,hv,hs⟩ := h
    obtain ⟨t,ht,he⟩ := ih _ (Finset.erase_ssubset hv)
    exact ⟨t,Relation.ReflTransGen.head (show R.step s (s.erase v) from ⟨v,hv,hs,rfl⟩) ht,he⟩

theorem subset {s t : Finset V} (h : R.reaches s t) : t ⊆ s := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ e ih =>
    obtain ⟨v,_,_,rfl⟩ := e
    exact Finset.Subset.trans (Finset.erase_subset v _) ih

theorem greatest {s t u : Finset V} (h : R.reaches s t) (hu : R.fixed u) (hs : u ⊆ s) :
    u ⊆ t := by
  induction h with
  | refl => exact hs
  | tail _ e ih =>
    obtain ⟨v,_,hv,rfl⟩ := e
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_,ih hx⟩
    rintro rfl
    exact hu _ hx (R.hereditary ih hv)

theorem unique {s t u : Finset V} (ht : R.reaches s t) (tt : R.fixed t)
    (hu : R.reaches s u) (uu : R.fixed u) : t = u :=
  Finset.Subset.antisymm (R.greatest hu tt (R.subset ht)) (R.greatest ht uu (R.subset hu))

variable {K A : Type} [Semiring K] [AddCommMonoid A] [Module K A]

def certified (K : Type) [Semiring K] [Module K A] (edge : V → V → Prop) (z : V → A) : Prop :=
  ∀ s v, v ∈ s → R.safe s v → ∀ c : V → K,
    (∀ x, ¬edge v x → c x = 0) → (∑ x ∈ s, c x • z x) = 0 → ∀ x ∈ s, c x = 0

def supported (w : V → V → K) (s : Finset V) : Prop := ∀ x ∉ s, ∀ y, w x y = 0

variable [Fintype V] {edge : V → V → Prop} {z : V → A} {w : V → V → K}

/-- Any equilibrium on the full graph restricts without loss to any
survivor set, including the unique terminal set. -/
theorem keep (hs : R.certified K edge z) (sym : ∀ x y, w x y = w y x)
    (off : ∀ x y, ¬edge x y → w x y = 0) (eq : ∀ x, ∑ y, w x y • z y = 0)
    {t : Finset V} (h : R.reaches Finset.univ t) : supported w t := by
  induction h with
  | refl => exact fun x hx => False.elim (hx (Finset.mem_univ x))
  | @tail s t _ e ih =>
    obtain ⟨v,hv,he,rfl⟩ := e
    have van (y : V) (hy : y ∉ s) : w v y = 0 := (sym _ _).trans (ih y hy v)
    have bal : ∑ y ∈ s, w v y • z y = 0 := by
      rw [← eq v]
      exact Finset.sum_subset (Finset.subset_univ s)
        (fun y _ hy => by rw [van _ hy,zero_smul])
    intro x hx y
    by_cases xv : x = v
    · subst x
      by_cases hy : y ∈ s
      · exact hs s v hv he (w v) (off v) bal y hy
      · exact van y hy
    · exact ih x (fun hm => hx (Finset.mem_erase.mpr ⟨xv,hm⟩)) y

theorem empty (hs : R.certified K edge z) (sym : ∀ x y, w x y = w y x)
    (off : ∀ x y, ¬edge x y → w x y = 0) (eq : ∀ x, ∑ y, w x y • z y = 0)
    (h : R.reaches Finset.univ ∅) : ∀ x y, w x y = 0 :=
  fun x => R.keep hs sym off eq h x (Finset.notMem_empty x)

end Rule
end Peel
end PeelScope

section CutCountScope
/-! Cut counts for peeled radial graphs on capped orientable surfaces.
The lower charge d - 4 + 2b/3 is kept in integer arithmetic. -/
namespace CutCount
open Finset

/-- Without a protected consecutive pair, the successor of each unmarked
selected corner has to be outside the selected set. -/
lemma gaps {H : Type} [Fintype H] [DecidableEq H] (next : H ≃ H)
    (later marked : Finset H)
    (noPair : ∀ x ∈ later, next x ∈ later → x ∈ marked) :
    2 * later.card ≤ Fintype.card H + marked.card := by
  have h : (later \ marked).card ≤ (univ \ later).card := by
    apply card_le_card_of_injOn next _ next.injective.injOn
    intro x hx
    obtain ⟨hl,hm⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => hm (noPair _ hl h)⟩
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at h
  have hl : later.card ≤ (later \ marked).card + marked.card := card_le_card_sdiff_add_card
  have he : later.card ≤ Fintype.card H := card_le_univ _
  omega

structure Star where
  degree : ℕ
  marks : ℕ
  earlier : ℕ
  later : ℕ
  triple : Bool
  size : 3 ≤ degree
  trivalent : degree = 3 → marks = 3
  atMostOne : earlier ≤ 1
  order : later + earlier ≤ degree
  blocked : 3 ≤ later → triple = false → 2 * later ≤ degree + marks

def cuts (s : Star) : ℕ := if s.triple then s.later - 3 else s.later - 2

lemma cost (s : Star) : 3 * cuts s + 9 + 3 * s.earlier ≤ 3 * s.degree + 2 * s.marks := by
  have h := s.size
  have h₃ := s.trivalent
  have h₁ := s.atMostOne
  have hr := s.order
  have hb := s.blocked
  unfold cuts
  split
  · omega
  · rename_i hn
    have hf : s.triple = false := Bool.eq_false_iff.mpr hn
    have hh : 3 ≤ s.later → 2 * s.later ≤ s.degree + s.marks := fun k => hb k hf
    omega

lemma charge (s : Star) : 12 ≤ 3 * s.degree + 2 * s.marks := by
  have h := s.size
  have h' := s.trivalent
  omega

lemma root (s : Star) (hr : s.later = s.degree)
    (blockedTriple : s.degree = 3 → s.triple = false) : 1 ≤ cuts s := by
  have h := s.size
  unfold cuts
  split
  · rename_i ht
    have hn : s.degree ≠ 3 := fun he => (Bool.eq_false_iff.mp (blockedTriple he)) ht
    omega
  · omega

variable {V : Type} [Fintype V]

theorem bound (S : V → Star) (h g c J : ℕ)
    (euler : (∑ v, (S v).degree) + J + 8*c = 4 * Fintype.card V + 8*h)
    (walks : 2 * (∑ v, (S v).marks) ≤ 3*J)
    (roots : (∑ v, (S v).earlier) + c = Fintype.card V)
    (genus : h ≤ g) (nc : 1 ≤ c) :
    c ≤ h ∧ (∑ v, cuts (S v)) + 7*c ≤ 8*g ∧ (∑ v, cuts (S v)) ≤ 8*g - 7 := by
  have a := sum_le_sum (s := (univ : Finset V)) (fun v _ => cost (S v))
  have b := sum_le_sum (s := (univ : Finset V)) (fun v _ => charge (S v))
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at a b
  omega

end CutCount
end CutCountScope

section CutRankScope
/-! Linear algebra for removing a system of independent rows.
We keep the cokernel itself, without choosing any nonvanishing minor. -/
noncomputable section
namespace CutRank
open LinearMap Module

variable {K X Y U C : Type} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup U] [Module K U] [AddCommGroup C] [Module K C]

variable (u : X →ₗ[K] U) (c : X →ₗ[K] C) (t : Y →ₗ[K] X)

def toDefect : C →ₗ[K] ((U × C) ⧸ range (u.prod c)) :=
  (range (u.prod c)).mkQ.comp (inr K U C)

theorem onto (h : Function.Surjective u) : Function.Surjective (toDefect u c) := by
  intro z
  obtain ⟨⟨a,b⟩,rfl⟩ := (range (u.prod c)).mkQ_surjective z
  obtain ⟨x,hx⟩ := h a
  refine ⟨b - c x, ?_⟩
  symm
  change (Submodule.Quotient.mk (a,b) : (U × C) ⧸ range (u.prod c)) =
    Submodule.Quotient.mk (0,b - c x)
  rw [Submodule.Quotient.eq]
  refine ⟨x,?_⟩
  change (u x,c x) = (a - 0,b - (b - c x))
  rw [hx, sub_zero, sub_sub_cancel]

theorem pull (ht : range t = ker u) : ker (toDefect u c) = range (c.comp t) := by
  ext b
  rw [mem_ker]
  change (Submodule.Quotient.mk (0,b) : (U × C) ⧸ range (u.prod c)) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨x,hx⟩
    have hm : x ∈ range t := by
      rw [ht, mem_ker]
      exact congrArg Prod.fst hx
    obtain ⟨y,rfl⟩ := hm
    exact ⟨y,congrArg Prod.snd hx⟩
  · rintro ⟨y,rfl⟩
    have hz : t y ∈ ker u := ht ▸ (show t y ∈ range t from ⟨y,rfl⟩)
    exact ⟨t y, Prod.ext (mem_ker.mp hz) rfl⟩

/-- Projecting the allowed motions onto the uncut tangent, then evaluating
the cut differentials, preserves the full linear obstruction space. -/
def transfer (hu : Function.Surjective u) (ht : range t = ker u) :
    (C ⧸ range (c.comp t)) ≃ₗ[K] ((U × C) ⧸ range (u.prod c)) :=
  (Submodule.quotEquivOfEq _ _ (pull u c t ht).symm).trans
    ((toDefect u c).quotKerEquivOfSurjective (onto u c hu))

theorem defect [Module.Finite K C] (hu : Function.Surjective u) (ht : range t = ker u) :
    finrank K ((U × C) ⧸ range (u.prod c)) + finrank K (range (c.comp t)) = finrank K C := by
  rw [← (transfer u c t hu ht).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

theorem full (hu : Function.Surjective u) (ht : range t = ker u) :
    Function.Surjective (u.prod c) ↔ Function.Surjective (c.comp t) := by
  constructor
  · intro h b
    obtain ⟨x,hx⟩ := h (0,b)
    have h0 : x ∈ range t := by
      rw [ht,mem_ker]
      exact congrArg Prod.fst hx
    obtain ⟨y,rfl⟩ := h0
    exact ⟨y,congrArg Prod.snd hx⟩
  · rintro h ⟨a,b⟩
    obtain ⟨x,hx⟩ := hu a
    obtain ⟨y,hy⟩ := h (b - c x)
    have hz : t y ∈ ker u := ht ▸ (show t y ∈ range t from ⟨y,rfl⟩)
    change c (t y) = b - c x at hy
    refine ⟨t y + x, ?_⟩
    change (u (t y + x), c (t y + x)) = (a,b)
    rw [map_add, map_add, mem_ker.mp hz, hx, hy, zero_add, sub_add_cancel]

end CutRank
end
end CutRankScope

section SurfaceAuditScope
namespace LegendreMap

theorem surface :
(∀ {V F J : Type} [Fintype V] [Fintype J] [DecidableEq J]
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
     Module.finrank K (LinearMap.range (c.comp t)) = Module.finrank K C)
    := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro V F J _ _ _ S hm
    rw [← Insertion.shorten, ← (FaceAtlas.classify S).2]
    simp only [MapGeometry.literal hm, FaceRank.deficient]
  · intro V J _ _ _ D
    refine ⟨PrimeLabels.finite _,?_⟩
    intro W F _ S hd hm
    rw [← AtlasFamily.classify hd]
    simp only [MapGeometry.literal hm, FaceRank.deficient]
  · intro V _ R s
    obtain ⟨t,h,f⟩ := R.terminal s
    exact ⟨t,⟨h,f⟩,fun _ e => R.unique e.1 e.2 h f⟩
  · intro V _ S h g c J e w r a n
    exact (CutCount.bound S h g c J e w r a n).2.2
  · intro K X Y U C _ _ _ _ _ _ _ _ _ _ u c t h k
    exact CutRank.defect u c t h k

end LegendreMap
end SurfaceAuditScope

section AffineGridScope
/-! The actual affine determinant matrix of a rectangular torus.
Points have three real coordinates. Each row is indexed by one square. -/
noncomputable section
namespace AffineGrid
open Grid Shape

abbrev Index (p q : ℕ) := Ix p × Ix q
abbrev Positions (p q : ℕ) := Index p q → Pt ℝ
abbrev Scalars (p q : ℕ) := Ix p → Ix q → ℝ

variable {p q : ℕ}

def square (f : Index p q) : Quad (Index p q) :=
  (f, (f.1+1,f.2), (f.1,f.2+1), (f.1+1,f.2+1))

def affine (v : Pt ℝ) : E := Fin.cons 1 v
def direction (v : Pt ℝ) : E := Fin.cons 0 v
def spatial (x : E) : Pt ℝ := fun k => x k.succ

def column (x : Positions p q) (i : Ix p) (j : Ix q) : E := affine (x (i,j))

def normal (A B C : Pt ℝ) : Cov where
  toFun z := tr (B-A) (C-A) (spatial z - z 0 • A)
  map_add' x y := by
    simp only [tr,spatial,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  map_smul' r x := by
    simp only [tr,spatial,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def face (x : Positions p q) (i : Ix p) (j : Ix q) : Cov :=
  normal (x (i,j)) (x (i+1,j)) (x (i,j+1))

lemma eval_normal (A B C D : Pt ℝ) :
    normal A B C (affine D) = tr (B-A) (C-A) (D-A) := by
  change tr (B-A) (C-A) (spatial (affine D) - (affine D) 0 • A) = _
  have e : spatial (affine D) = D := by ext k; simp [spatial,affine]
  rw [e,show (affine D) 0 = 1 from rfl,one_smul]

lemma eval_dir (A B C D : Pt ℝ) :
    normal A B C (direction D) = tr (B-A) (C-A) D := by
  change tr (B-A) (C-A) (spatial (direction D) - (direction D) 0 • A) = _
  have e : spatial (direction D) = D := by ext k; simp [spatial,direction]
  rw [e,show (direction D) 0 = 0 from rfl,zero_smul,sub_zero]

def fits (x : Positions p q) (s t : Scalars p q) : Prop :=
  ∀ i j, x (i+1,j+1) = (1-s i j-t i j) • x (i,j) + s i j • x (i+1,j) + t i j • x (i,j+1)

/-- Exact incidences with the plane through the first three corners, and
the fourth corner in their affine span. -/
def Admissible (x : Positions p q) : Prop :=
  (∀ i j k l, tr (x (i+1,j)-x (i,j)) (x (i,j+1)-x (i,j)) (x (k,l)-x (i,j)) = 0 ↔
    (k = i ∨ k = i+1) ∧ (l = j ∨ l = j+1)) ∧ ∃ s t, fits x s t

theorem exact_iff (x : Positions p q) :
    Admissible x ↔ Proper (column x) (face x) ∧ ∃ s t, fits x s t := by
  simp only [Admissible,Proper,column,face,eval_normal]

def jac (x : Positions p q) : Matrix (Index p q) (Coord (Index p q)) ℝ :=
  Matrix.of (fun f c => diff x (unitMove c) (square f))

/-- The row is differentiated by moving exactly one coordinate. -/
lemma variation (x : Positions p q) (f : Index p q) (c : Coord (Index p q)) (z : ℝ) :
    vol (x + z • unitMove c) (square f) = vol x (square f) + z * jac x f c +
    z^2 * diff (unitMove c) x (square f) + z^3 * vol (unitMove c) (square f) := by
  simp only [jac,Matrix.of_apply,vol,diff,tr,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma coefficient (A B C D a b c d : Pt ℝ) (s t : ℝ)
    (hf : D = (1-s-t) • A + s • B + t • C) :
    tr (b-a) (C-A) (D-A) + tr (B-A) (c-a) (D-A) + tr (B-A) (C-A) (d-a) =
      (s+t-1) * normal A B C (direction a) + (-s) * normal A B C (direction b) +
      (-t) * normal A B C (direction c) + normal A B C (direction d) := by
  rw [hf,eval_dir,eval_dir,eval_dir,eval_dir]
  simp only [tr, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,smul_eq_mul]
  ring

lemma linear_combination_face (A B C D : Pt ℝ) (s t w : ℝ)
    (hf : D = (1-s-t) • A + s • B + t • C) :
    ((s+t-1)*w) • affine A + (-s*w) • affine B + (-t*w) • affine C + w • affine D = 0 := by
  rw [hf]
  ext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp [affine]
    ring
  · simp [affine]
    ring

end AffineGrid
end
end AffineGridScope

section AffineBalanceScope
/-! Expand a weighted sum of the affine Jacobian rows by vertex.
Each fourth-corner weight specifies the other three weights on that face. -/
noncomputable section
namespace AffineGrid
open Grid Shape
variable {p q : ℕ}

def wa (s t : Scalars p q) (w : Index p q → ℝ) : Scalars p q :=
  fun i j => (s i j + t i j - 1)*w (i,j)
def wb (s : Scalars p q) (w : Index p q → ℝ) : Scalars p q :=
  fun i j => -s i j*w (i,j)
def wc (t : Scalars p q) (w : Index p q → ℝ) : Scalars p q :=
  fun i j => -t i j*w (i,j)
def wd (w : Index p q → ℝ) : Scalars p q := fun i j => w (i,j)

def assembled (x : Positions p q) (s t : Scalars p q) (w : Index p q → ℝ)
    (i : Ix p) (j : Ix q) : Cov :=
  wa s t w i j • face x i j + wb s w (i-1) j • face x (i-1) j +
    wc t w i (j-1) • face x i (j-1) + wd w (i-1) (j-1) • face x (i-1) (j-1)

def unit (r : Fin 3) : E := direction (Pi.single r 1)

lemma effect (H : Cov) (m n : Index p q) (r : Fin 3) :
    H (direction (unitMove (m,r) n)) = if n = m then H (unit r) else 0 := by
  by_cases he : n = m
  · subst n
    have eq : (unitMove (m,r) m : Pt ℝ) = Pi.single r 1 := by
      ext i
      simp [unitMove,Pi.single_apply]
    rw [eq,if_pos rfl]
    rfl
  · have eq : (unitMove (m,r) n : Pt ℝ) = 0 := by
      ext i
      simp [unitMove,he]
    have hz : direction 0 = 0 := by
      ext k
      fin_cases k <;> rfl
    rw [eq,hz,map_zero,if_neg he]

lemma zero_of_unit (H : Cov) (x : Pt ℝ)
    (hx : H (affine x) = 0) (hu : ∀ r, H (unit r) = 0) : H = 0 := by
  apply LinearMap.ext
  intro z
  have splitz : z = z 0 • affine x + (z 1 - z 0 * x 0) • unit 0 +
      (z 2 - z 0 * x 1) • unit 1 + (z 3 - z 0 * x 2) • unit 2 := by
    ext k
    fin_cases k
    · change z 0 = z 0 * 1 + (z 1 - z 0 * x 0) * 0 +
        (z 2 - z 0 * x 1) * 0 + (z 3 - z 0 * x 2) * 0
      ring
    · change z 1 = z 0 * x 0 + (z 1 - z 0 * x 0) * 1 +
        (z 2 - z 0 * x 1) * 0 + (z 3 - z 0 * x 2) * 0
      ring
    · change z 2 = z 0 * x 1 + (z 1 - z 0 * x 0) * 0 +
        (z 2 - z 0 * x 1) * 1 + (z 3 - z 0 * x 2) * 0
      ring
    · change z 3 = z 0 * x 2 + (z 1 - z 0 * x 0) * 0 +
        (z 2 - z 0 * x 1) * 0 + (z 3 - z 0 * x 2) * 1
      ring
  calc
    H z = H (z 0 • affine x + (z 1 - z 0 * x 0) • unit 0 +
      (z 2 - z 0 * x 1) • unit 1 + (z 3 - z 0 * x 2) • unit 2) := congrArg H splitz
    _ = 0 := by simp only [map_add,map_smul,hx,hu,smul_zero,add_zero]

variable {x : Positions p q} {s t : Scalars p q}

lemma base_zero (hp : Proper (column x) (face x)) (s t : Scalars p q)
    (w : Index p q → ℝ) (i : Ix p) (j : Ix q) :
    assembled x s t w i j (column x i j) = 0 := by
  have ea := (hp i j i j).mpr ⟨Or.inl rfl,Or.inl rfl⟩
  have eb := (hp (i-1) j i j).mpr ⟨Or.inr (sub_add_cancel i 1).symm,Or.inl rfl⟩
  have ec := (hp i (j-1) i j).mpr ⟨Or.inl rfl,Or.inr (sub_add_cancel j 1).symm⟩
  have ed := (hp (i-1) (j-1) i j).mpr
    ⟨Or.inr (sub_add_cancel i 1).symm,Or.inr (sub_add_cancel j 1).symm⟩
  simp only [assembled,LinearMap.add_apply,LinearMap.smul_apply,ea,eb,ec,ed,smul_zero,add_zero]

variable [NeZero p] [NeZero q]

lemma distribute (hf : fits x s t) (w : Index p q → ℝ)
    (i : Ix p) (j : Ix q) (r : Fin 3) :
    (jac x).vecMulLinear w ((i,j),r) = assembled x s t w i j (unit r) := by
  have one (m : Index p q) :
      w m * jac x m ((i,j),r) =
      (if m = (i,j) then w m * ((s m.1 m.2 + t m.1 m.2 - 1)*face x m.1 m.2 (unit r)) else 0) +
      (if m = (i-1,j) then w m * (-s m.1 m.2 * face x m.1 m.2 (unit r)) else 0) +
      (if m = (i,j-1) then w m * (-t m.1 m.2 * face x m.1 m.2 (unit r)) else 0) +
      (if m = (i-1,j-1) then w m * face x m.1 m.2 (unit r) else 0) := by
    rcases m with ⟨a,b⟩
    change w (a,b) * diff x (unitMove ((i,j),r)) (square (a,b)) = _
    let u : Index p q → Pt ℝ := unitMove ((i,j),r)
    have h := coefficient _ _ _ _ (u (a,b)) (u (a+1,b)) (u (a,b+1)) (u (a+1,b+1))
      _ _ (hf a b)
    change diff x (unitMove ((i,j),r)) (square (a,b)) =
      (s a b+t a b-1) * face x a b (direction (unitMove ((i,j),r) (a,b))) +
      -s a b * face x a b (direction (unitMove ((i,j),r) (a+1,b))) +
      -t a b * face x a b (direction (unitMove ((i,j),r) (a,b+1))) +
        face x a b (direction (unitMove ((i,j),r) (a+1,b+1))) at h
    rw [h]
    simp only [effect, Prod.mk.injEq, eq_sub_iff_add_eq, mul_add, mul_ite, mul_zero]
  rw [Matrix.vecMulLinear_apply,Matrix.vecMul_apply_eq_sum]
  simp only [one, Finset.sum_add_distrib, Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    assembled,wa,wb,wc,wd,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem equivalence (hp : Proper (column x) (face x)) (hf : fits x s t)
    (w : Index p q → ℝ) :
    (jac x).vecMulLinear w = 0 ↔
    Equilibrium (column x) (face x) (wa s t w) (wb s w) (wc t w) (wd w) := by
  constructor
  · intro h
    constructor
    · intro i j
      exact linear_combination_face _ _ _ _ _ _ (w (i,j)) (hf i j)
    · intro i j
      apply zero_of_unit _ (x (i,j)) (base_zero hp s t w i j)
      intro r
      rw [← distribute hf w i j r, h]
      rfl
  · intro e
    ext c
    rcases c with ⟨⟨i,j⟩,r⟩
    have h : assembled x s t w i j = 0 := e.2 i j
    rw [distribute hf w i j r,h]
    rfl

end AffineGrid
end
end AffineBalanceScope

section AffineRankScope
/-! Rank comparison between flag equations and the literal affine Jacobian. -/
noncomputable section
namespace AffineGrid
open Grid Module

variable {p q n : ℕ}
lemma separated (h : 3 ≤ n) (a : Ix n) : ¬(a+1 = a-1 ∨ a+1 = a-1+1) := by
  have h₁ := ZMod.val_natCast_of_lt (n := n) (a := 1) (by omega)
  have h₂ := ZMod.val_natCast_of_lt (n := n) (a := 2) (by omega)
  rw [Nat.cast_one] at h₁
  rw [show (2 : ℕ) = 1+1 from rfl,Nat.cast_add,Nat.cast_one] at h₂
  rintro (e|e)
  · have hx : (1 : Ix n)+1 = 0 := by linear_combination e
    rw [hx,ZMod.val_zero] at h₂
    omega
  · have hx : (1 : Ix n) = 0 := by linear_combination e
    rw [hx,ZMod.val_zero] at h₁
    omega

variable {x : Positions p q} {s t : Scalars p q}

lemma three (hp : 3 ≤ p) (hq : 3 ≤ q) (hx : Proper (column x) (face x))
    (i : Ix p) (j : Ix q) (a b c : ℝ)
    (h : a • column x i j + b • column x (i+1) j + c • column x i (j+1) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hb : b = 0 := by
    have ha := (hx (i-1) j i j).mpr ⟨Or.inr (sub_add_cancel i 1).symm,Or.inl rfl⟩
    have hc := (hx (i-1) j i (j+1)).mpr ⟨Or.inr (sub_add_cancel i 1).symm,Or.inr rfl⟩
    have hn := mt (hx (i-1) j (i+1) j).mp (fun g => separated hp i g.1)
    have hh := congrArg (face x (i-1) j) h
    simp only [map_add,map_smul,map_zero,smul_eq_mul,ha,hc,mul_zero,add_zero,zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_right hn
  rw [hb,zero_smul,add_zero] at h
  have hc : c = 0 := by
    have ha := (hx i (j-1) i j).mpr ⟨Or.inl rfl,Or.inr (sub_add_cancel j 1).symm⟩
    have hn := mt (hx i (j-1) i (j+1)).mp (fun g => separated hq j g.2)
    have hh := congrArg (face x i (j-1)) h
    simp only [map_add,map_smul,map_zero,smul_eq_mul,ha,mul_zero,zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_right hn
  rw [hc,zero_smul,add_zero] at h
  exact ⟨by simpa [column,affine] using congrFun h 0,hb,hc⟩

lemma recover (hp : 3 ≤ p) (hq : 3 ≤ q) (hx : Proper (column x) (face x)) (hf : fits x s t)
    {a b c d : Scalars p q} (h : Equilibrium (column x) (face x) a b c d) :
    a = wa s t (Function.uncurry d) ∧ b = wb s (Function.uncurry d) ∧
      c = wc t (Function.uncurry d) := by
  let w := Function.uncurry d
  have he (i : Ix p) (j : Ix q) : a i j = wa s t w i j ∧
      b i j = wb s w i j ∧ c i j = wc t w i j := by
    have h1 := h.1 i j
    have h2 : wa s t w i j • column x i j + wb s w i j • column x (i+1) j +
        wc t w i j • column x i (j+1) + d i j • column x (i+1) (j+1) = 0 :=
      linear_combination_face _ _ _ _ _ _ (d i j) (hf i j)
    have h3 : (a i j - wa s t w i j) • column x i j +
        (b i j - wb s w i j) • column x (i+1) j +
        (c i j - wc t w i j) • column x i (j+1) = 0 := by
      calc
        _ = (a i j • column x i j + b i j • column x (i+1) j +
            c i j • column x i (j+1) + d i j • column x (i+1) (j+1)) -
            (wa s t w i j • column x i j + wb s w i j • column x (i+1) j +
            wc t w i j • column x i (j+1) + d i j • column x (i+1) (j+1)) := by module
        _ = 0 := by rw [h1,h2,sub_zero]
    simpa only [sub_eq_zero] using three hp hq hx i j _ _ _ h3
  exact ⟨funext fun i => funext fun j => (he i j).1,
    funext fun i => funext fun j => (he i j).2.1,
    funext fun i => funext fun j => (he i j).2.2⟩

variable [NeZero p] [NeZero q]

theorem formula (x : Positions p q) :
    (jac x).rank + finrank ℝ (LinearMap.ker (jac x).vecMulLinear) = p*q := by
  have h := (jac x).vecMulLinear.finrank_range_add_finrank_ker
  rw [range_vecMulLinear, ← Matrix.rank_eq_finrank_span_row, finrank_pi] at h
  simpa [Index,Ix,ZMod.card] using h

theorem full (hp : 3 ≤ p) (hq : 3 ≤ q) (hx : Admissible x) :
    (jac x).rank = p*q ↔ Free (column x) (face x) := by
  obtain ⟨ex,s,t,hf⟩ := (exact_iff x).mp hx
  have hf' : (jac x).rank = p*q ↔
      ∀ w, (jac x).vecMulLinear w = 0 → w = 0 := by
    rw [← LinearMap.ker_eq_bot', ← Submodule.finrank_eq_zero]
    have h := formula x
    omega
  rw [hf']
  constructor
  · intro h a b c d eq i j
    obtain ⟨rfl,rfl,rfl⟩ := recover hp hq ex hf eq
    have hw := h (Function.uncurry d) ((equivalence ex hf _).mpr eq)
    have hd : d i j = 0 := congrFun hw (i,j)
    simp only [hw,wa,wb,wc,Pi.zero_apply,mul_zero,hd,and_self]
  · intro h w hw
    have eq := (equivalence ex hf w).mp hw
    exact funext fun z => (h _ _ _ _ eq z.1 z.2).2.2.2

theorem eight (x : Positions 3 3) (hx : Admissible x) : (jac x).rank = 8 := by
  have hn : (jac x).rank ≠ 3*3 := fun h => fontene
    ⟨column x, face x, ((exact_iff x).mp hx).1, (full (by decide) (by decide) hx).mp h⟩
  obtain ⟨ex,s,t,hf⟩ := (exact_iff x).mp hx
  let L := LinearMap.ker (jac x).vecMulLinear
  let f : L →ₗ[ℝ] ℝ := (LinearMap.proj (R := ℝ) (φ := fun _ : Index 3 3 => ℝ)
    (0,0)).comp L.subtype
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w h
    change w.val (0,0) = 0 at h
    have eq := (equivalence ex hf w.val).mp w.property
    have hz : wa s t w.val 0 0 = 0 := by rw [wa,h,mul_zero]
    have all := Grid.drop_one _ _ ex _ _ _ _ eq hz
    exact Subtype.ext (funext fun z => (all z.1 z.2).2.2.2)
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_self] at le
  change finrank ℝ (LinearMap.ker (jac x).vecMulLinear) ≤ 1 at le
  have h := formula x
  omega

end AffineGrid
end
end AffineRankScope

section AffineWitnessScope
/-! Affine points on a scaled parabola plus a twisted cubic.
The exact signed volume factors into a nonzero scale and the four-vertex test. -/
noncomputable section
namespace AffineGrid
open Grid Shape
variable {p q : ℕ}

private def label {n : ℕ} (i : Ix n) : ℝ := i.val

private lemma label_eq {n : ℕ} [NeZero n] (i k : Ix n) :
    label i = label k ↔ i = k := by
  simp only [label, Nat.cast_inj, (ZMod.val_injective n).eq_iff]

private def flat (x y : ℝ) : E := ![0, x, y, 0]

private def parabola (t a : ℝ) : E := flat (t * a) (-(t * a * (a + 1)))

private def cubic (b : ℝ) : E := ![1, b ^ 2, b ^ 3, b]

/-- A single scale avoids cancellation for every pair of a face and a vertex. -/
private lemma choose_scale {I J : Type} [Finite I] [Finite J]
    (r : I → I → ℝ) (s : I → J → J → ℝ) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ i j k l, s i j l - t * r i k = 0 ↔ r i k = 0 ∧ s i j l = 0 := by
  let ratio : I × J × I × J → ℝ := fun (i, j, k, l) => s i j l / r i k
  obtain ⟨t, hx⟩ := ((Set.finite_range ratio).insert 0).exists_notMem
  have hn : t ≠ 0 := fun e => hx (Or.inl e)
  have ht : t ∉ Set.range ratio := fun e => hx (Or.inr e)
  refine ⟨t, hn, fun i j k l => ?_⟩
  constructor
  · intro h
    have e := sub_eq_zero.mp h
    have hr : r i k = 0 := by
      by_contra hn
      exact ht ⟨(i, j, k, l), (div_eq_iff hn).mpr e⟩
    exact ⟨hr, by rw [e, hr, mul_zero]⟩
  · rintro ⟨hr, hs⟩
    rw [hs, hr, mul_zero, sub_zero]

private def edge (n : ℕ) : E := cubic ((n : ℝ) + 1) - cubic n

/-- The second differences of the cubic at 0 and 1 span the plane of the parabola. -/
private lemma flat_eq (x y : ℝ) :
    flat x y = (x - y / 6) • (edge 1 - edge 0) +
      (y / 6 - x / 2) • (edge 2 - edge 1) := by
  funext r
  fin_cases r <;> norm_num [flat, edge, cubic] <;> ring

private lemma cubic_covers {p q : ℕ} (hq : 4 ≤ q) (t : ℝ) :
    Covers (fun i : Ix p => parabola t (label i)) (fun j : Ix q => cubic (label j)) := by
  intro L h i
  have he (n : ℕ) (hn : n + 1 < q) : L (edge n) = 0 := by
    have hn' : n < q := by omega
    have e : L (cubic (label ((n : Ix q) + 1)) - cubic (label (n : Ix q))) = 0 :=
      h (n : Ix q)
    unfold label at e
    rw [← Nat.cast_succ, ZMod.val_natCast_of_lt (show n.succ < q from hn),
      ZMod.val_natCast_of_lt hn', Nat.cast_succ] at e
    exact e
  have hf (x y : ℝ) : L (flat x y) = 0 := by
    rw [flat_eq, map_add, map_smul, map_smul, map_sub, map_sub,
      he 0 (by omega), he 1 (by omega), he 2 (by omega)]
    simp
  unfold parabola
  rw [map_sub, hf, hf, sub_zero]

private def point (t a b : ℝ) : Pt ℝ := ![t*a+b^2,-(t*a*(a+1))+b^3,b]

private lemma volume (t a a' b b' c d : ℝ) :
    tr (point t a' b - point t a b) (point t a b' - point t a b)
      (point t c d - point t a b) =
      (-t*(a'-a)*(b'-b)) *
        ((d-b)*(d-b')*(d+(a+a'+1+b+b')) - t*((c-a)*(c-a'))) := by
  simp [tr,point]
  ring

private lemma moving (t a b : ℝ) : affine (point t a b) = parabola t a + cubic b := by
  ext k
  fin_cases k <;> norm_num [point,parabola,flat,cubic,affine]

private def sample (p q : ℕ) (t : ℝ) : Positions p q :=
  fun f => point t (label f.1) (label f.2)

private lemma fit_sample (t : ℝ) :
    fits (sample p q t) (fun _ _ => 1) (fun _ _ => 1) := by
  intro i j
  ext k
  fin_cases k <;> norm_num [sample,point] <;> ring

private lemma step [NeZero p] (hp : 3 ≤ p) (i : Ix p) : label (i+1) - label i ≠ 0 := by
  rw [Ne,sub_eq_zero,label_eq]
  intro e
  exact separated hp i (Or.inr (e.trans (sub_add_cancel i 1).symm))

theorem witness [NeZero p] [NeZero q] (hp : 3 ≤ p) (hq : 3 ≤ q) :
    ∃ x : Positions p q, Admissible x ∧ (4 ≤ q → Free (column x) (face x)) := by
  let r (i k : Ix p) := (label k - label i) * (label k - label (i + 1))
  let s (i : Ix p) (j l : Ix q) :=
    (label l - label j) * (label l - label (j + 1)) *
      (label l + (label i + label (i + 1) + 1 + label j + label (j + 1)))
  obtain ⟨t,ht,h⟩ := choose_scale r s
  have ad : Admissible (sample p q t) := by
    refine ⟨?_,_,_,fit_sample t⟩
    intro i j k l
    have nz := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ht) (step hp i)) (step hq j)
    change tr (point t (label (i+1)) (label j) - point t (label i) (label j))
      (point t (label i) (label (j+1)) - point t (label i) (label j))
      (point t (label k) (label l) - point t (label i) (label j)) = 0 ↔ _
    rw [volume,mul_eq_zero,or_iff_right nz]
    refine (h i j k l).trans ?_
    have hpos : label l + (label i + label (i + 1) + 1 + label j + label (j + 1)) ≠ 0 := by
      unfold label
      positivity
    simp only [r,s,mul_eq_zero,hpos,or_false,sub_eq_zero,label_eq]
  refine ⟨sample p q t,ad,?_⟩
  intro hq'
  have hx := ((exact_iff _).mp ad).1
  have e : column (sample p q t) =
      fun i j => parabola t (label i) + cubic (label j) := by
    funext i j
    exact moving _ _ _
  rw [e] at hx ⊢
  exact additive_free hp hq _ _ _ hx (cubic_covers hq' t)

def turn (x : Positions p q) : Positions q p := fun f => x (f.2,f.1)

theorem turn_ok {x : Positions p q} (h : Admissible x) : Admissible (turn x) := by
  obtain ⟨e,s,t,hf⟩ := h
  constructor
  · intro i j k l
    have hh (a b c : Pt ℝ) : tr a b c = -tr b a c := by unfold tr; ring
    change tr (x (j,i+1) - x (j,i)) (x (j+1,i)-x (j,i)) (x (l,k)-x (j,i)) = 0 ↔ _
    rw [hh,neg_eq_zero,e,and_comm]
  · refine ⟨fun i j => t j i,fun i j => s j i,?_⟩
    intro i j
    change x (j+1,i+1) = (1-t j i-s j i) • x (j,i) +
      t j i • x (j,i+1) + s j i • x (j+1,i)
    rw [hf]
    module

theorem turn_free {x : Positions p q} (h : Free (column x) (face x)) :
    Free (column (turn x)) (face (turn x)) := by
  have e (i : Ix q) (j : Ix p) : face (turn x) i j = -face x j i := by
    apply LinearMap.ext
    intro z
    change tr (x (j,i+1) - x (j,i)) (x (j+1,i)-x (j,i)) (spatial z-z 0 • x (j,i)) =
      -tr (x (j+1,i) - x (j,i)) (x (j,i+1)-x (j,i)) (spatial z-z 0 • x (j,i))
    unfold tr
    ring
  intro a b c d stress i j
  have eq : Equilibrium (column x) (face x) (fun u v => a v u) (fun u v => c v u)
      (fun u v => b v u) (fun u v => d v u) := by
    constructor
    · intro u v
      rw [add_right_comm (a v u • column x u v)]
      exact stress.1 v u
    · intro u v
      rw [add_right_comm (a v u • face x u v)]
      have g := stress.2 v u
      simp only [e,smul_neg,← neg_add,neg_eq_zero] at g
      exact g
  obtain ⟨ha,hc,hb,hd⟩ := h _ _ _ _ eq j i
  exact ⟨ha,hb,hc,hd⟩

end AffineGrid
end
end AffineWitnessScope

section AffineAuditScope
namespace LegendreMap

theorem affine :
(∀ (p q : ℕ) [NeZero p] [NeZero q], 3 ≤ p → 3 ≤ q →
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
    z^3 * Shape.vol (Shape.unitMove c) (AffineGrid.square f))
    := by
  refine ⟨?_,AffineGrid.eight,?_,?_⟩
  · intro p q _ _ hp hq
    obtain ⟨x,hx,hw⟩ := AffineGrid.witness hp hq
    refine ⟨⟨x,hx⟩,?_,?_⟩
    · rintro ⟨y,hy,hr⟩ ⟨rfl,rfl⟩
      rw [AffineGrid.eight y hy] at hr
      contradiction
    · intro h
      by_cases q4 : 4 ≤ q
      · exact ⟨x,hx,(AffineGrid.full hp hq hx).mpr (hw q4)⟩
      · obtain ⟨y,hy,hm⟩ := AffineGrid.witness hq hp
        have hn := AffineGrid.turn_ok hy
        exact ⟨AffineGrid.turn y,hn,(AffineGrid.full hp hq hn).mpr
          (AffineGrid.turn_free (hm (by omega)))⟩
  · intro p q _ _ hp hq x hx
    exact AffineGrid.full hp hq hx
  · intro p q x f c z
    exact AffineGrid.variation x f c z

end LegendreMap
end AffineAuditScope

section OldTestsScope
/-!
A face test has four distinct vertices. Keep every old name, and replace
each new name by its position. There are only four possible placeholders
regardless of the number of added vertices. Only the set of resulting
patterns, without the multiplicities, is visible to the rank catalogue.
-/
noncomputable section
namespace OldTests
open Shape FaceAtlas AtlasFamily Insertion PrimeLabels MvPolynomial

variable {V W F J : Type}

abbrev Pattern (V : Type) := Quad (V ⊕ Fin 4)

def slot (i : Fin 4) : V ⊕ W → V ⊕ Fin 4 := Sum.elim Sum.inl (fun _ => .inr i)

def mask (q : Quad (V ⊕ W)) : Pattern V :=
  (slot 0 q.1, slot 1 q.2.1, slot 2 q.2.2.1, slot 3 q.2.2.2)

def shown (S : Table (V ⊕ W) F J) : Set (Pattern V) :=
  Set.range (fun q : {q // test S q} => mask q.val)

def poly (p : Pattern V) : Guard (Coord V) (Coord (Fin 4)) :=
  vol lettersAll p

def terms (p : Pattern V) : Set (Pol (Coord V)) := coefficients poly p

lemma evaluate (x : Coord V → ℝ) (u : Coord (Fin 4) → ℝ) (p : Pattern V) :
    eval u (reduce x (poly p)) = vol (config x u) p := by
  have h := eval_letter x u
  unfold reduce at h
  simp only [poly, vol, tr, reduce, Pi.sub_apply, map_add, map_sub, map_mul,h]

lemma slot_eq (x : Coord V → ℝ) (y : Coord W → ℝ) (u : Coord (Fin 4) → ℝ)
    (v : V ⊕ W) (i : Fin 4) (h : ∀ w, v = .inr w → ∀ k, u (i,k) = y (w,k)) :
    config x u (slot i v) = config x y v := by
  cases v with
  | inl v => rfl
  | inr w => exact funext (h w rfl)

lemma compare_vol (x : Coord V → ℝ) (y : Coord W → ℝ) (u : Coord (Fin 4) → ℝ)
    (a b c d : V ⊕ W)
    (ha : ∀ w, a = .inr w → ∀ k, u (0,k) = y (w,k))
    (hb : ∀ w, b = .inr w → ∀ k, u (1,k) = y (w,k))
    (hc : ∀ w, c = .inr w → ∀ k, u (2,k) = y (w,k))
    (hd : ∀ w, d = .inr w → ∀ k, u (3,k) = y (w,k)) :
    vol (config x u) (mask (a,b,c,d)) = vol (config x y) (a,b,c,d) := by
  change tr (config x u (slot 1 b) - config x u (slot 0 a))
    (config x u (slot 2 c) - config x u (slot 0 a))
    (config x u (slot 3 d) - config x u (slot 0 a)) = _
  rw [slot_eq x y u a 0 ha, slot_eq x y u b 1 hb,
      slot_eq x y u c 2 hc, slot_eq x y u d 3 hd]
  rfl

lemma replace_fresh (x : Coord V → ℝ) {S : Table (V ⊕ W) F J}
    {q : Quad (V ⊕ W)} (hq : test S q) :
    (∃ y, vol (config x y) q ≠ 0) ↔ ∃ u, vol (config x u) (mask q) ≠ 0 := by
  classical
  rcases q with ⟨a,b,c,d⟩
  change a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ f, onFace S f a ∧ onFace S f b ∧
    onFace S f c ∧ ¬onFace S f d at hq
  obtain ⟨hab,hac,hbc,f,ha,hb,hc,hd⟩ := hq
  have had : a ≠ d := fun e => hd (e ▸ ha)
  have hbd : b ≠ d := fun e => hd (e ▸ hb)
  have hcd : c ≠ d := fun e => hd (e ▸ hc)
  constructor
  · rintro ⟨y,hy⟩
    let u : Coord (Fin 4) → ℝ := fun p =>
      if p.1 = 0 then config x y a p.2 else if p.1 = 1 then config x y b p.2
      else if p.1 = 2 then config x y c p.2 else config x y d p.2
    refine ⟨u, ?_⟩
    have h := compare_vol x y u a b c d
      (by rintro w rfl k; simp [u,config,points])
      (by rintro w rfl k; simp [u,config,points])
      (by rintro w rfl k; simp [u,config,points])
      (by rintro w rfl k; simp [u,config,points])
    rwa [h]
  · rintro ⟨u,hu⟩
    let y : Coord W → ℝ := fun p =>
      if a = .inr p.1 then u (0,p.2) else if b = .inr p.1 then u (1,p.2)
      else if c = .inr p.1 then u (2,p.2) else u (3,p.2)
    refine ⟨y, ?_⟩
    have h := compare_vol x y u a b c d
      (by rintro w rfl k; simp [y])
      (by rintro w rfl k; simp [y,hab])
      (by rintro w rfl k; simp [y,hac,hbc])
      (by rintro w rfl k; simp [y,had,hbd,hcd])
    rwa [← h]

lemma exists_value {τ : Type} (p : MvPolynomial τ ℝ) :
    p ≠ 0 ↔ ∃ y, eval y p ≠ 0 := by
  constructor
  · intro hn
    by_contra h
    apply hn
    apply MvPolynomial.funext
    intro y
    rw [map_zero]
    by_contra hy
    exact h ⟨y,hy⟩
  · rintro ⟨y,hy⟩ h
    exact hy (by rw [h,map_zero])

def family (S : Table (V ⊕ W) F J) (q : {q // test S q}) : Set (Pol (Coord V)) :=
  terms (mask q.val)

theorem equivalent (S : Table (V ⊕ W) F J) (x : Coord V → ℝ) :
    passes (coefficients (checks S)) x ↔ passes (family S) x := by
  change _ ↔ passes (coefficients (fun q : {q // test S q} => poly (mask q.val))) x
  rw [detected, detected]
  apply forall_congr'
  intro q
  rw [exists_value, exists_value]
  simp only [evaluated, evaluate]
  exact replace_fresh x q.property

end OldTests
end
end OldTestsScope

section RankCatalogueScope
/-!
Classify every attainable Jacobian rank. The construction uses the rank
strata of the original rows, before the combinatorics of any extension
are available. New columns are identically zero. Pulling the filters
back to the original variables uses a separate choice of four test
points for each mask and then simultaneous specialization.
-/
noncomputable section
namespace RankCatalogue
open Shape FaceAtlas AtlasFamily OldTests PrimeLabels Insertion

variable {V W F J : Type} {D : J → Quad V} {S : Table (V ⊕ W) F J}

def matrix (D : J → Quad V) (x : Coord V → ℝ) : Matrix J (Coord V) ℝ :=
  Matrix.of fun j p => diff (points x) (unitMove p) (D j)

lemma old_col (h : extendsRows D S) (x : Coord V → ℝ) (y : Coord W → ℝ) (p : Coord V) :
    (FaceRank.jacobian S (config x y)).col (liftCol p) = (matrix D x).col p := by
  funext j
  change diff (config x y) (unitMove (liftCol p)) (cell S j) =
    diff (points x) (unitMove p) (D j)
  rw [h j, diff_lift]

lemma extra_col (h : extendsRows D S) (x : Coord V → ℝ) (y : Coord W → ℝ)
    (w : W) (k : Fin 3) :
    (FaceRank.jacobian S (config x y)).col (.inr w,k) = 0 := by
  funext j
  change diff (config x y) (unitMove (.inr w,k)) (cell S j) = 0
  rw [h j, diff_new]

lemma preserve [Fintype V] [Fintype W] (h : extendsRows D S)
    (x : Coord V → ℝ) (y : Coord W → ℝ) :
    (FaceRank.jacobian S (config x y)).rank = (matrix D x).rank := by
  rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col]
  suffices hspan : Submodule.span ℝ (Set.range (FaceRank.jacobian S (config x y)).col) =
      Submodule.span ℝ (Set.range (matrix D x).col) by rw [hspan]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨(v|w),k⟩,rfl⟩
    · exact Submodule.subset_span ⟨(v,k),(old_col h x y (v,k)).symm⟩
    · rw [extra_col h]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact Submodule.subset_span ⟨liftCol p,old_col h x y p⟩

def banned (P : Ideal (Pol (Coord V))) : Set (Pattern V) :=
  {p | ∀ f ∈ terms p, f ∈ P}

lemma avoid (S : Table (V ⊕ W) F J) (P : Ideal (Pol (Coord V))) :
    survives (family S) P ↔ Disjoint (banned P) (shown S) := by
  rw [Set.disjoint_left]
  constructor
  · rintro h _ hb ⟨q,rfl⟩
    obtain ⟨f,hf,hn⟩ := h q
    exact hn (hb f hf)
  · intro h q
    by_contra hn
    apply h (a := mask q.val) _ ⟨q,rfl⟩
    intro f hf
    by_contra ht
    exact hn ⟨f,hf,ht⟩

variable [Fintype V]

def layer (D : J → Quad V) (r : ℕ) : Set (Coord V → ℝ) :=
  {x | x ∈ base D ∧ (matrix D x).rank = r}

def families (D : J → Quad V) (r : ℕ) : Set (Set (Pattern V)) :=
  banned '' labels (layer D r)

theorem finite (D : J → Quad V) (r : ℕ) : (families D r).Finite :=
  (PrimeLabels.finite _).image _

theorem upper [Fintype J] (D : J → Quad V) (r : ℕ) (hr : Fintype.card J < r) :
    families D r = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨P,hP,rfl⟩
  have hp : P.IsPrime := hP.1.1
  obtain ⟨x,hx,_⟩ := specialize hP (P.ne_top_iff_one.mp hp.ne_top)
  exact hr.not_ge (hx.2 ▸ (matrix D x).rank_le_card_height)

theorem spectrum [Fintype W] (hd : extendsRows D S) (hm : MapGeometry.MapData S) (r : ℕ) :
    (∃ z, MapGeometry.B S z ∧ (FaceRank.jacobian S z).rank = r) ↔
      ∃ A ∈ families D r, Disjoint A (shown S) := by
  classical
  have old : (∃ z, MapGeometry.B S z ∧ (FaceRank.jacobian S z).rank = r) ↔
      ∃ x ∈ layer D r, passes (family S) x := by
    constructor
    · rintro ⟨z,hz,hr⟩
      obtain ⟨x,y,rfl⟩ := all_configs z
      have h := (AtlasFamily.guarded x y hd).mp ((MapGeometry.literal hm).mpr hz)
      rw [preserve hd] at hr
      exact ⟨x,⟨h.1,hr⟩,(equivalent S x).mp ((fresh (checks S) x).mp ⟨y,h.2⟩)⟩
    · rintro ⟨x,hx,h⟩
      obtain ⟨y,hy⟩ := (fresh (checks S) x).mpr ((equivalent S x).mpr h)
      exact ⟨config x y, (MapGeometry.literal hm).mp
        ((AtlasFamily.guarded x y hd).mpr ⟨hx.1,hy⟩), (preserve hd x y).trans hx.2⟩
  rw [old, feasibility]
  constructor
  · rintro ⟨P,hP,h⟩
    exact ⟨_,⟨P,hP,rfl⟩,(avoid S P).mp h⟩
  · rintro ⟨_,⟨P,hP,rfl⟩,h⟩
    exact ⟨P,hP,(avoid S P).mpr h⟩

theorem hits {α : Type} (L : Set (Set α)) (hL : L.Finite) (T : Set α) :
    (¬ ∃ A ∈ L, Disjoint A T) ↔
    ∃ s : Finset α, ↑s ⊆ T ∧ s.card ≤ L.ncard ∧ ∀ A ∈ L, ∃ i ∈ s, i ∈ A := by
  classical
  constructor
  · intro h
    have hmeet (A : L) : ∃ i ∈ T, i ∈ A.val := by
      by_contra hn
      apply h
      refine ⟨A.val,A.property,Set.disjoint_left.mpr ?_⟩
      exact fun i hi ht => hn ⟨i,ht,hi⟩
    let : Fintype L := hL.fintype
    choose pick good using hmeet
    refine ⟨Finset.univ.image pick,?_,?_,?_⟩
    · intro i hi
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
      exact (good a).1
    · exact Finset.card_image_le.trans (by rw [Finset.card_univ, Set.fintypeCard_eq_ncard])
    · intro A hA
      let a : L := ⟨A,hA⟩
      exact ⟨pick a,Finset.mem_image.mpr ⟨a, Finset.mem_univ _,rfl⟩,(good a).2⟩
  · rintro ⟨s,ht,_,hs⟩ ⟨A,hA,h⟩
    obtain ⟨i,hi,hb⟩ := hs A hA
    exact Set.disjoint_left.mp h hb (ht hi)

end RankCatalogue
end
end RankCatalogueScope

section CatalogueAuditScope
namespace LegendreMap

/-- The same finite lists determine every rank for every triangular completion. -/
theorem allRanks :
∀ {V J : Type} [Fintype V] [Fintype J] (D : J → Shape.Quad V),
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
         ∀ A ∈ RankCatalogue.families D (Fintype.card J), ∃ i ∈ s, i ∈ A))
    := by
  intro V J _ _ D
  refine ⟨RankCatalogue.finite D, RankCatalogue.upper D, ?_⟩
  intro W F _ S hd hm
  have reach := RankCatalogue.spectrum hd hm
  refine ⟨reach, ?_⟩
  rw [← RankCatalogue.hits _ (RankCatalogue.finite D _) _, ← reach]
  constructor
  · rintro ⟨⟨z,hz⟩,h⟩
    refine ⟨⟨_,h z hz,(reach _).mp ⟨z,hz,rfl⟩⟩,?_⟩
    rintro ⟨y,hy,he⟩
    exact (h y hy).ne he
  · rintro ⟨⟨r,_,hr⟩,no⟩
    obtain ⟨z,hz,_⟩ := (reach r).mpr hr
    refine ⟨⟨z,hz⟩,?_⟩
    intro y hy
    exact lt_of_le_of_ne (FaceRank.jacobian S y).rank_le_card_height
      (fun e => no ⟨y,hy,e⟩)

end LegendreMap
end CatalogueAuditScope

section ChartTransferScope
/-! Comparison of two charts by clearing denominators. A rational map from
an incidence component containing a lifted generic point has zero ideal
contained in the prime of the original component. -/
noncomputable section
namespace ChartTransfer
open MvPolynomial

variable {σ K S L H : Type} [Field K] [CommRing S] [Field L] [Field H]

theorem kernel_le (a : MvPolynomial σ K →+* L)
    (b : S →+* L) (u : S →+* H) (c : K →+* S)
    (survive : ∀ t, u t = 0 → b t = 0)
    (constant : ∀ k, b (c k) = a (C k))
    (num den : σ → S) (nz : ∀ i, b (den i) ≠ 0)
    (values : ∀ i, b (num i) = b (den i) * a (X i)) :
    RingHom.ker (eval₂Hom (u.comp c) (fun i => u (num i) / u (den i))) ≤
      RingHom.ker a := by
  let e := eval₂Hom (u.comp c) (fun i => u (num i) / u (den i))
  have clear (f : MvPolynomial σ K) : ∃ g h : S, b h ≠ 0 ∧
      b g = b h * a f ∧ u g = u h * e f := by
    induction f using MvPolynomial.induction_on with
    | C k => exact ⟨c k,1,by simp,by simp [constant],by simp [e]⟩
    | add f g hf hg =>
      obtain ⟨s,t,ht,hs,hs'⟩ := hf
      obtain ⟨v,w,hw,hv,hv'⟩ := hg
      refine ⟨s*w+v*t,t*w,by rw [map_mul]; exact mul_ne_zero ht hw,?_,?_⟩
      · rw [map_add,map_mul,map_mul,map_mul,map_add,hs,hv]
        ring
      · rw [map_add,map_mul,map_mul,map_mul,map_add,hs',hv']
        ring
    | mul_X f i hf =>
      obtain ⟨s,t,ht,hs,hs'⟩ := hf
      have hd : u (den i) ≠ 0 := fun h => nz i (survive _ h)
      refine ⟨s*num i,t*den i, by rw [map_mul]; exact mul_ne_zero ht (nz i),?_,?_⟩
      · simp only [map_mul,hs,values]
        ring
      · have hi : u (num i) = u (den i) * e (X i) := by
          rw [show e (X i) = u (num i) / u (den i) from eval₂Hom_X' _ _ _,
            mul_div_cancel₀ _ hd]
        rw [map_mul,map_mul,map_mul,hs',hi]
        ring
  intro f hf
  change e f = 0 at hf
  obtain ⟨g,h,hn,hb,hu⟩ := clear f
  rw [hf,mul_zero] at hu
  exact (mul_eq_zero.mp (hb.symm.trans (survive _ hu))).resolve_left hn

variable {E M R : Type} [Fintype E] [CommRing R]

theorem descend (P : Ideal R) [P.IsPrime] (π : R →+* K)
    (hπ : RingHom.ker π = P)
    (A : E → M → R)
    (h : ∀ w : E → K, TwoTests.relation (fun i m => π (A i m)) w → ∀ i, w i = 0)
    (w : E → P.ResidueField)
    (hw : TwoTests.relation (fun i m => algebraMap R P.ResidueField (A i m)) w) :
    ∀ i, w i = 0 := by
  obtain ⟨c,hc,t,ht⟩ := LocalBound.liftCoeffs P w
  have eq (x : R) : π x = 0 ↔ algebraMap R P.ResidueField x = 0 := by
    rw [Ideal.algebraMap_residueField_eq_zero,← hπ]
    rfl
  have hrel : TwoTests.relation (fun i m => π (A i m)) (π ∘ t) := by
    intro m
    have z : algebraMap R P.ResidueField (∑ i, t i * A i m) = 0 := by
      simp only [map_sum,map_mul,ht,mul_assoc,← Finset.mul_sum,hw m,mul_zero]
    simpa only [map_sum,map_mul,Function.comp_apply] using (eq _).mpr z
  intro i
  have hi := (eq _).mp (h (π ∘ t) hrel i)
  rw [ht] at hi
  exact (mul_eq_zero.mp hi).resolve_left hc

lemma expand [AddCommGroup M] [Module K M] (f : (E → K) →ₗ[K] M) [DecidableEq E] (z : E → K) :
    f z = ∑ i, z i • f (Pi.single i 1) := by
  have he : z = ∑ i, z i • Pi.single i (1 : K) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv => lhs; rw [he,map_sum]
  simp only [map_smul]

theorem onto [AddCommGroup M] [Module K M] (J : M →ₗ[K] (E → K))
    (h : ∀ w, TwoTests.relation (fun i m => J m i) w → ∀ i, w i = 0) :
    Function.Surjective J := by
  classical
  apply LinearMap.dualMap_injective_iff.mp
  intro f g he
  let b : E → K := fun i => (f-g) (Pi.single i 1)
  have hb : TwoTests.relation (fun i m => J m i) b := by
    intro m
    have hx : (f-g) (J m) = 0 :=
      sub_eq_zero.mpr (congrArg (fun a : Module.Dual K M => a m) he)
    rw [expand] at hx
    simpa only [b,smul_eq_mul,mul_comm] using hx
  apply sub_eq_zero.mp
  apply LinearMap.ext
  intro z
  rw [expand]
  have hk (i : E) : (f-g) (Pi.single i 1) = 0 := h b hb i
  simp [hk]

theorem rank [Fintype M] (J : Matrix E M K)
    (h : ∀ w, TwoTests.relation (fun i m => J i m) w → ∀ i, w i = 0) :
    J.rank = Fintype.card E := by
  apply LinearIndependent.rank_matrix
  rw [Fintype.linearIndependent_iff]
  intro w hw
  apply h w
  intro m
  have hm := congrFun hw m
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Matrix.row] using hm

end ChartTransfer
end
end ChartTransferScope

section JetPlaneScope
/-! The plane through three points. Work over an arbitrary commutative
ring first, so that the same identity controls the first variation. -/
noncomputable section
namespace JetPlane
open Shape TrivSqZeroExt FlagMoves
variable {R K V : Type} [CommRing R] [Field K]

def lin (y : Fin 4 → R) (x : Pt R) : R :=
  y 1 * x 0 + y 2 * x 1 + y 3 * x 2

def ev (y : Fin 4 → R) (x : Pt R) : R := y 0 + lin y x

lemma sub_ev (y : Fin 4 → R) (x a : Pt R) :
    lin y (x-a) = ev y x - ev y a := by
  simp only [ev,lin,Pi.sub_apply]
  ring

lemma alternating (y : Fin 4 → R) (b c d t : Pt R) :
    lin y t * tr b c d = lin y b * tr t c d + lin y c * tr b t d +
      lin y d * tr b c t := by
  unfold lin tr
  ring

lemma plane (y : Fin 4 → R) (a b c d t : Pt R)
    (ha : ev y a = 0) (hb : ev y b = 0) (hc : ev y c = 0) :
    ev y t * tr (b-a) (c-a) (d-a) = ev y d * tr (b-a) (c-a) (t-a) := by
  simpa only [sub_ev,ha,hb,hc,sub_zero,zero_mul,zero_add] using
    alternating y (b-a) (c-a) (d-a) (t-a)

def atom (a b : K) : DualNumber K := (a,b)

omit [Field K] in
lemma fst_atom (a b : K) : fst (atom a b) = a := rfl
omit [Field K] in
lemma snd_atom (a b : K) : snd (atom a b) = b := rfl

def jet {ι : Type} (x u : ι → K) : ι → DualNumber K := fun i => atom (x i) (u i)

lemma fst_ev (y z : Fin 4 → K) (x u : Pt K) :
    fst (ev (jet y z) (jet x u)) = ev y x := by
  simp only [ev,lin,jet,fst_add,fst_mul,fst_atom]

lemma fst_vol (x u : V → Pt K) (q : Quad V) :
    fst (vol (fun v => jet (x v) (u v)) q) = vol x q := by
  simp only [vol,tr,jet,Pi.sub_apply,fst_add,fst_sub,fst_mul,fst_atom]

lemma snd_vol (x u : V → Pt K) (q : Quad V) :
    snd (vol (fun v => jet (x v) (u v)) q) = diff x u q := by
  simp only [vol,diff,tr,jet,Pi.sub_apply,snd_add,snd_sub,DualNumber.snd_mul,
    fst_sub,fst_mul,fst_atom,snd_atom]
  ring

/-- With zero flag variations at the first three points, vanishing of
the last flag variation is equivalent to vanishing of the volume variation.
The outsider certifies a genuine plane and a nonzero anchor area. -/
lemma test (x u : V → Pt K) (y z : Fin 4 → K) (a b c d t : V)
    (ha : ev (jet y z) (jet (x a) (u a)) = 0)
    (hb : ev (jet y z) (jet (x b) (u b)) = 0)
    (hc : ev (jet y z) (jet (x c) (u c)) = 0)
    (hd : ev y (x d) = 0) (ht : ev y (x t) ≠ 0)
    (ht' : vol x (a,b,c,t) ≠ 0) :
    diff x u (a,b,c,d) = 0 ↔ ev (jet y z) (jet (x d) (u d)) = 0 := by
  let j := fun v => jet (x v) (u v)
  have h : ev (jet y z) (j t) * vol j (a,b,c,d) =
      ev (jet y z) (j d) * vol j (a,b,c,t) :=
    plane _ _ _ _ _ _ ha hb hc
  have hz : vol x (a,b,c,d) = 0 := by
    have h' := congrArg fst h
    simp only [j,fst_mul,fst_ev,fst_vol,hd,zero_mul] at h'
    exact (mul_eq_zero.mp h').resolve_left ht
  have he := congrArg snd h
  simp only [j,DualNumber.snd_mul,fst_ev,fst_vol,snd_vol,hz,hd,mul_zero,zero_mul,
    zero_add,add_zero] at he
  constructor
  · intro hu
    rw [hu,mul_zero] at he
    apply TrivSqZeroExt.ext
    · rw [fst_ev,hd,fst_zero]
    · rw [snd_zero]
      exact (mul_eq_zero.mp he.symm).resolve_right ht'
  · intro hu
    rw [hu,snd_zero,zero_mul] at he
    exact (mul_eq_zero.mp he).resolve_left ht

def scale (r : Motion V K) (v : V) := r (.inl v,0)
def normal (r : Motion V K) (v : V) (i : Fin 3) := r (.inl v,i.succ) / scale r v
def changeAt (r s : Motion V K) (v : V) (i : Fin 3) :=
  (s (.inl v,i.succ) - scale s v * normal r v i) / scale r v
def form (r : Motion V K) (f : V) (i : Fin 4) := r (.inr f,i)

lemma scale_jet (r s : Motion V K) (v : V) (hn : scale r v ≠ 0) (i : Fin 3) :
    atom (scale r v) (scale s v) * jet (normal r v) (changeAt r s v) i =
    atom (r (.inl v,i.succ)) (s (.inl v,i.succ)) := by
  apply TrivSqZeroExt.ext
  · simp only [jet,fst_mul,fst_atom,normal,mul_div_cancel₀ _ hn]
  · simp only [jet,DualNumber.snd_mul,fst_atom,snd_atom,changeAt,mul_div_cancel₀ _ hn,
      sub_add_cancel]

lemma scale_ev (r : Motion V K) (v f : V) (hn : scale r v ≠ 0) :
    scale r v * ev (form r f) (normal r v) = value r v f := by
  have h (i : Fin 3) : scale r v * normal r v i = r (.inl v,i.succ) :=
    mul_div_cancel₀ _ hn
  have h' (j : Fin 4) (i : Fin 3) : scale r v * (form r f j * normal r v i) =
      form r f j * r (.inl v,i.succ) := by rw [mul_left_comm,h]
  simp only [ev,lin,mul_add,h',value,Fin.sum_univ_four]
  change scale r v * form r f 0 +
    (form r f 1 * r (.inl v,1) + form r f 2 * r (.inl v,2) + form r f 3 * r (.inl v,3)) = _
  unfold form scale
  ring

lemma ev_zero (r : Motion V K) (v f : V) (hn : scale r v ≠ 0) :
    ev (form r f) (normal r v) = 0 ↔ value r v f = 0 := by
  rw [← scale_ev r v f hn,mul_eq_zero,or_iff_right hn]

variable {B : V → V → Prop}

lemma scale_snd (r s : Motion V K) (e : Flag B) (hn : scale r e.val.1 ≠ 0) :
    snd (atom (scale r e.val.1) (scale s e.val.1) *
      ev (jet (form r e.val.2) (form s e.val.2))
         (jet (normal r e.val.1) (changeAt r s e.val.1))) =
      (sys B).row r e s := by
  rcases e with ⟨⟨v,f⟩,hf⟩
  let a := atom (scale r v) (scale s v)
  let y := jet (form r f) (form s f)
  let x := jet (normal r v) (changeAt r s v)
  have h (i : Fin 3) : a * (y i.succ * x i) =
      y i.succ * atom (r (.inl v,i.succ)) (s (.inl v,i.succ)) := by
    rw [mul_left_comm]
    exact congrArg (y i.succ * ·) (scale_jet r s v hn i)
  have h' : a * ev y x = a * y 0 +
      (y 1 * atom (r (.inl v,1)) (s (.inl v,1)) + y 2 * atom (r (.inl v,2)) (s (.inl v,2)) +
       y 3 * atom (r (.inl v,3)) (s (.inl v,3))) := by
    simp only [ev,lin,mul_add]
    rw [show a * (y 1 * x 0) = _ from h 0, show a * (y 2 * x 1) = _ from h 1,
        show a * (y 3 * x 2) = _ from h 2]
    rfl
  change snd (a * ev y x) = _
  rw [h']
  simp only [QuadraticSystem.System.row,sys,Fin.sum_univ_four,snd_add,DualNumber.snd_mul,
    a,y,jet,form,scale,fst_atom,snd_atom]
  ring

lemma jet_zero (r s : Motion V K) (e : Flag B) (hn : scale r e.val.1 ≠ 0)
    (hx : exactFlags B r) :
    ev (jet (form r e.val.2) (form s e.val.2))
         (jet (normal r e.val.1) (changeAt r s e.val.1)) = 0 ↔
      (sys B).row r e s = 0 := by
  have hz := (ev_zero r _ _ hn).mpr ((hx _ _).mpr e.property)
  rw [← scale_snd r s e hn,DualNumber.snd_mul,fst_ev,hz,mul_zero,add_zero,
      fst_atom,mul_eq_zero,or_iff_right hn]
  constructor
  · intro h
    rw [h,snd_zero]
  · intro h
    exact TrivSqZeroExt.ext (by rw [fst_ev,hz,fst_zero]) (by rw [h,snd_zero])

end JetPlane
end
end JetPlaneScope

section FaceProjectionScope
/-! Pass from the homogeneous incidence rows to the actual affine
volume rows, with variables indexed by the vertices and three coordinates. -/
noncomputable section
namespace AffinePrime
open Shape GridBars JetPlane TwoTests
open MvPolynomial

variable {V K R : Type} [Field K] [CommRing R] {p q : ℕ}

def points (x : Coord V → R) (v : V) (k : Fin 3) := x (v,k)

def east (f : Node p q) : Node p q := (f.1+1,f.2)
def north (f : Node p q) : Node p q := (f.1,f.2+1)
def far (f : Node p q) : Node p q := (f.1+1,f.2+1)
def outside (f : Node p q) : Node p q := (f.1+1+1,f.2)

def cut (f v : Node p q) : Quad (Node p q) := (f,east f,north f,v)
def square (f : Node p q) := cut f (far f)

def det (x : Coord (Node p q) → R) (f v : Node p q) : R :=
  vol (points x) (cut f v)

def equations (p q : ℕ) (K : Type) [Field K] : Ideal (MvPolynomial (Coord (Node p q)) K) :=
  Ideal.span (Set.range (fun f => det X f (far f)))

def exactLocus (x : Coord (Node p q) → R) : Prop := ∀ f v, det x f v = 0 ↔ B v f

def jacobian (x : Coord (Node p q) → R) : Matrix (Node p q) (Coord (Node p q)) R :=
  Matrix.of (fun f c => diff (points x) (unitMove c) (square f))

abbrev genericPoint (P : Ideal (MvPolynomial (Coord (Node p q)) K)) [P.IsPrime]
    (i : Coord (Node p q)) := algebraMap _ P.ResidueField (X i : MvPolynomial _ K)

lemma outsider (hp : 3 ≤ p) (f : Node p q) : ¬ B (outside f) f :=
  fun h => h.1.elim (two_ne hp f.1) (one_ne hp (f.1+1))

lemma baseB (f : Node p q) : B f f := ⟨Or.inl rfl,Or.inl rfl⟩
lemma eastB (f : Node p q) : B (east f) f := ⟨Or.inr rfl,Or.inl rfl⟩
lemma northB (f : Node p q) : B (north f) f := ⟨Or.inl rfl,Or.inr rfl⟩
lemma farB (f : Node p q) : B (far f) f := ⟨Or.inr rfl,Or.inr rfl⟩

open FlagMoves (Motion Flag value exactFlags sys)

def normalized (r : Motion V K) (i : Coord V) : K := normal r i.1 i.2
def velocity (r s : Motion V K) (i : Coord V) : K := changeAt r s i.1 i.2

lemma incident {r : Motion (Node p q) K} (hx : exactFlags B r) (hn : ∀ v, scale r v ≠ 0)
    (v f : Node p q) : ev (form r f) (normal r v) = 0 ↔ B v f :=
  (ev_zero r v f (hn v)).trans (hx v f)

lemma planar (hp : 3 ≤ p) {r : Motion (Node p q) K} (hx : exactFlags B r)
    (hn : ∀ v, scale r v ≠ 0) (f : Node p q) :
    det (normalized r) f (far f) = 0 := by
  have hv := fun v => (incident hx hn v f).mpr
  have ht := mt (incident hx hn (outside f) f).mp (outsider hp f)
  have he := plane (form r f) (normal r f) (normal r (east f)) (normal r (north f))
     (normal r (far f)) (normal r (outside f)) (hv _ (baseB f)) (hv _ (eastB f)) (hv _ (northB f))
  rw [hv _ (farB f),zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_left ht

lemma compare_row (hp : 3 ≤ p) {r : Motion (Node p q) K} (hx : exactFlags B r)
    (hn : ∀ v, scale r v ≠ 0) (he : exactLocus (normalized r)) (s : Motion (Node p q) K)
    (f : Node p q)
    (ha : (sys B).row r ⟨(f,f),baseB f⟩ s = 0)
    (hb : (sys B).row r ⟨(east f,f),eastB f⟩ s = 0)
    (hc : (sys B).row r ⟨(north f,f),northB f⟩ s = 0) :
    diff (points (normalized r)) (points (velocity r s)) (square f) = 0 ↔
      (sys B).row r ⟨(far f,f),farB f⟩ s = 0 := by
  have ht := mt (incident hx hn (outside f) f).mp (outsider hp f)
  have ht' := mt (he f (outside f)).mp (outsider hp f)
  have h (v : Node p q) (h : B v f) := jet_zero r s ⟨(v,f),h⟩ (hn v) hx
  exact (JetPlane.test (normal r) (changeAt r s) (form r f) (form s f) f (east f) (north f)
    (far f) (outside f) ((h _ (baseB f)).mpr ha) ((h _ (eastB f)).mpr hb)
    ((h _ (northB f)).mpr hc) ((incident hx hn _ _).mpr (farB f)) ht ht').trans (h _ (farB f))

def flagMap {U : V → V → Prop} (r : Motion V K) :
    Motion V K →ₗ[K] (Flag U → K) where
  toFun s e := (sys U).row r e s
  map_add' s t := funext (fun e => Pulse.row_add (S := sys U) r e s t)
  map_smul' k s := funext (fun e => (sys U).row_scale r e s k)

def derivative (x : Coord V → K) (Q : Quad V) : (Coord V → K) →ₗ[K] K where
  toFun u := diff (points x) (points u) Q
  map_add' u v := by
    simp only [diff,tr,points,Pi.sub_apply,Pi.add_apply]
    ring
  map_smul' c u := by
    change diff (points x) (points (c • u)) Q = c * diff (points x) (points u) Q
    simp only [diff,tr,points,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring

lemma diff_sum [Fintype V] [DecidableEq V] (x u : Coord V → K) (Q : Quad V) :
    diff (points x) (points u) Q = ∑ i, u i * diff (points x) (unitMove i) Q := by
  have h (i : Coord V) : points (Pi.single i (1 : K)) = unitMove i := by
    funext v k
    simp only [points,Pi.single_apply,unitMove]
    split <;> simp_all
  have hh := ChartTransfer.expand (derivative x Q) u
  simpa only [derivative,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul,h] using hh

variable [NeZero p] [NeZero q]

lemma relation_sum (x u : Coord (Node p q) → K) (w : Node p q → K)
    (hw : relation (fun f i => jacobian x f i) w) :
    ∑ f, w f * diff (points x) (points u) (square f) = 0 := by
  simp only [diff_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have hi := congrArg (u i * ·) (hw i)
  simpa only [jacobian,Matrix.of_apply,Finset.mul_sum,mul_left_comm (u i),mul_zero] using hi

theorem projection (hp : 3 ≤ p) (hq : 3 ≤ q) {r : Motion (Node p q) K}
    (hx : exactFlags B r) (hn : ∀ v, scale r v ≠ 0) (he : exactLocus (normalized r))
    (hi : ∀ w, relation ((sys B).row r) w → ∀ e, w e = 0)
    (w : Node p q → K) (hw : relation (fun f i => jacobian (normalized r) f i) w) :
    ∀ f, w f = 0 := by
  intro g
  let target : Flag (@B p q) → K := fun e =>
    if e.val.1 = far e.val.2 ∧ e.val.2 = g then 1 else 0
  obtain ⟨s,hs⟩ := ChartTransfer.onto (flagMap (U := B) r) hi target
  have val (v f : Node p q) (h : B v f) :
      (sys B).row r ⟨(v,f),h⟩ s = if v = far f ∧ f = g then 1 else 0 :=
    congrFun hs ⟨(v,f),h⟩
  have isolate (f : Node p q) :
      diff (points (normalized r)) (points (velocity r s)) (square f) = 0 ↔ f ≠ g := by
    have a : f ≠ far f := fun h => one_ne hp f.1 (congrArg Prod.fst h.symm)
    have b : east f ≠ far f := fun h => one_ne hq f.2 (congrArg Prod.snd h.symm)
    have c : north f ≠ far f := fun h => one_ne hp f.1 (congrArg Prod.fst h.symm)
    rw [compare_row hp hx hn he s f (by rw [val,if_neg (fun e => a e.1)])
      (by rw [val,if_neg (fun e => b e.1)]) (by rw [val,if_neg (fun e => c e.1)]),val]
    simp
  have hh := relation_sum _ (velocity r s) w hw
  rw [Finset.sum_eq_single g] at hh
  · exact (mul_eq_zero.mp hh).resolve_right (fun hz => (isolate g).mp hz rfl)
  · intro f _ h
    rw [(isolate f).mpr h,mul_zero]
  · simp

end AffinePrime
end
end FaceProjectionScope

section LiftPrimeScope
/-! Lifting a generic point of the coplanarity variety to the flag
variety, and projecting an irreducible component back to it. -/
noncomputable section
namespace AffinePrime
open Shape GridBars JetPlane TwoTests MvPolynomial
open FlagMoves (Motion Flag value exactFlags sys)
open QuadraticSystem.System (generic)

variable {K L V : Type} [Field K] [Field L] {p q : ℕ}

abbrev Base (p q : ℕ) (K : Type) [CommSemiring K] := MvPolynomial (Coord (Node p q)) K
abbrev Flags (p q : ℕ) (K : Type) [CommSemiring K] := MvPolynomial (FlagMoves.Coord (Node p q)) K

def planeOf (a b c : Pt K) : Fin 4 → K :=
  let u := b-a
  let v := c-a
  ![-tr u v a, u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

def lift (x : Coord (Node p q) → K) : Motion (Node p q) K
  | (.inl v,i) => Fin.cases 1 (points x v) i
  | (.inr f,i) => planeOf (points x f) (points x (east f)) (points x (north f)) i

lemma planeOf_eq (a b c d : Pt K) :
    planeOf a b c 0 + d 0 * planeOf a b c 1 + d 1 * planeOf a b c 2 +
      d 2 * planeOf a b c 3 = tr (b-a) (c-a) (d-a) := by
  simp [planeOf,tr]
  ring

lemma lift_eq (x : Coord (Node p q) → K) (v f : Node p q) :
    value (lift x) v f = det x f v := by
  rw [value,Fin.sum_univ_four]
  change 1 * _ + _ + _ + _ = _
  rw [one_mul]
  exact planeOf_eq (points x f) (points x (east f)) (points x (north f)) (points x v)

lemma flag_eval (b : Flags p q K →+* L) (e : Flag (@B p q)) :
    b ((sys B).eqn X e) = value (fun i => b (X i)) e.val.1 e.val.2 := by
  simp only [QuadraticSystem.System.eqn,sys,map_sum,map_mul,value]

lemma det_eval (a : Base p q K →+* L) (f v : Node p q) :
    a (det X f v) = det (fun i => a (X i)) f v := by
  simp only [det,vol,tr,points,Pi.sub_apply,map_add,map_sub,map_mul]

lemma jac_eval (a : Base p q K →+* L) (f : Node p q) (i : Coord (Node p q)) :
    a (jacobian X f i) = jacobian (fun j => a (X j)) f i := by
  have hu (v : Node p q) (k : Fin 3) :
      a (unitMove i v k) = unitMove i v k := by
    unfold unitMove
    split <;> simp
  simp only [jacobian,Matrix.of_apply,diff,tr,Pi.sub_apply,points,map_add,map_sub,map_mul,hu]

lemma ker_res (P : Ideal (Base p q K)) [P.IsPrime] :
    RingHom.ker (algebraMap (Base p q K) P.ResidueField) = P := by
  ext t
  exact Ideal.algebraMap_residueField_eq_zero

lemma lift_component (x : Coord (Node p q) → L) (hx : exactLocus x)
    (b : Flags p q K →+* L) (h : ∀ i, b (X i) = lift x i) :
    ∃ Q ∈ ((sys (@B p q)).ideal K).minimalPrimes, Q ≤ RingHom.ker b := by
  let : (RingHom.ker b).IsPrime := RingHom.ker_isPrime b
  apply Ideal.exists_minimalPrimes_le
  apply Ideal.span_le.mpr
  rintro _ ⟨e,rfl⟩
  change b ((sys B).eqn X e) = 0
  rw [flag_eval,show (fun i => b (X i)) = lift x from funext h,lift_eq]
  exact (hx _ _).mpr e.property

lemma open_lift (x : Coord (Node p q) → L) (hx : exactLocus x)
    (b : Flags p q K →+* L) (h : ∀ i, b (X i) = lift x i)
    (Q : Ideal (Flags p q K)) [Q.IsPrime]
    (hQ : Q ∈ ((sys (@B p q)).ideal K).minimalPrimes) (hb : Q ≤ RingHom.ker b) :
    exactFlags B (generic Q) ∧ ∀ v, scale (generic Q) v ≠ 0 := by
  let u := algebraMap (Flags p q K) Q.ResidueField
  have survive (t : Flags p q K) (ht : u t = 0) : b t = 0 :=
    hb (Ideal.algebraMap_residueField_eq_zero.mp ht)
  constructor
  · intro v f
    constructor
    · intro hv
      let t : Flags p q K := ∑ i : Fin 4, X (.inl v,i) * X (.inr f,i)
      have ht : u t = 0 := by
        simpa only [t,map_sum,map_mul] using
          (show (∑ i : Fin 4, u (X (.inl v,i)) * u (X (.inr f,i))) = 0 from hv)
      have hz := survive _ ht
      simp only [t,map_sum,map_mul,h] at hz
      apply (hx f v).mp
      rw [← lift_eq]
      exact hz
    · intro hv
      let e : Flag (@B p q) := ⟨(v,f),hv⟩
      have ht : (sys B).eqn X e ∈ Q := hQ.1.2 (Ideal.subset_span (Set.mem_range_self e))
      have hz := Ideal.algebraMap_residueField_eq_zero.mpr ht
      rw [flag_eval] at hz
      exact hz
  · intro v hv
    have hz := survive (X (.inl v,0)) hv
    rw [h] at hz
    exact one_ne_zero (show (1 : L) = 0 from hz)

lemma projected_kernel (hp : 3 ≤ p) (P : Ideal (Base p q K)) [P.IsPrime]
    (hP : P ∈ (equations p q K).minimalPrimes)
    (Q : Ideal (Flags p q K)) [Q.IsPrime]
    (b : Flags p q K →+* P.ResidueField)
    (hb : Q ≤ RingHom.ker b) (hc : ∀ k, b (C k) = algebraMap _ P.ResidueField (C k : Base p q K))
    (ht : ∀ i, b (X i) = lift (genericPoint P) i)
    (hr : exactFlags B (generic Q)) (hn : ∀ v, scale (generic Q) v ≠ 0) :
    RingHom.ker (eval₂Hom ((algebraMap (Flags p q K) Q.ResidueField).comp C)
      (normalized (generic Q))) = P := by
  let u := algebraMap (Flags p q K) Q.ResidueField
  let a := algebraMap (Base p q K) P.ResidueField
  let e := eval₂Hom (u.comp C) (normalized (generic Q))
  let num := fun i : Coord (Node p q) => (X (.inl i.1,i.2.succ) : Flags p q K)
  let den := fun i : Coord (Node p q) => (X (.inl i.1,0) : Flags p q K)
  have hd (i) : b (den i) = 1 := by unfold den; rw [ht]; rfl
  have hv (i) : b (num i) = b (den i) * a (X i) := by
    rw [hd,one_mul]
    unfold num
    rw [ht]
    rfl
  have sub : RingHom.ker e ≤ P := by
    refine le_trans ?_ (ker_res P).le
    exact ChartTransfer.kernel_le a b u C
      (fun t h => hb (Ideal.algebraMap_residueField_eq_zero.mp h)) hc num den
      (fun i => by rw [hd]; exact one_ne_zero) hv
  have contain : equations p q K ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    rintro _ ⟨f,rfl⟩
    change e (det X f (far f)) = 0
    rw [det_eval,show (fun i => e (X i)) = normalized (generic Q) from
      funext (fun i => eval₂Hom_X' _ _ i)]
    exact planar hp hr hn f
  exact le_antisymm sub (hP.2 ⟨RingHom.ker_isPrime e,contain⟩ sub)

variable [NeZero p] [NeZero q]

lemma jacobian_transfer (P : Ideal (Base p q K)) [P.IsPrime]
    (e : Base p q K →+* L) (he : RingHom.ker e = P)
    (h : ∀ w, relation (fun f i => jacobian (fun k => e (X k)) f i) w → ∀ f, w f = 0)
    (w : Node p q → P.ResidueField)
    (hw : relation (fun f i => jacobian (genericPoint P) f i) w) : ∀ f, w f = 0 := by
  apply ChartTransfer.descend P e he (fun f i => jacobian X f i) _ w
  · simp only [jac_eval]
    exact hw
  · simp only [jac_eval]
    exact h

theorem full_rank (hp : 3 ≤ p) (hq : 3 ≤ q) (hs : ¬ (p = 3 ∧ q = 3))
    (P : Ideal (Base p q K)) [P.IsPrime]
    (hP : P ∈ (equations p q K).minimalPrimes)
    (hx : exactLocus (genericPoint P)) :
    (jacobian (genericPoint P)).rank = p*q := by
  let a := algebraMap (Base p q K) P.ResidueField
  let b : Flags p q K →+* P.ResidueField := eval₂Hom (a.comp C) (lift (genericPoint P))
  have hb (i) : b (X i) = lift (genericPoint P) i := eval₂Hom_X' _ _ _
  obtain ⟨Q,hQ,hsub⟩ := lift_component _ hx b hb
  let : Q.IsPrime := hQ.1.1
  obtain ⟨hr,hn⟩ := open_lift _ hx b hb Q hQ hsub
  let e := eval₂Hom ((algebraMap (Flags p q K) Q.ResidueField).comp C) (normalized (generic Q))
  have he : RingHom.ker e = P := projected_kernel hp P hP Q b hsub
    (fun k => eval₂Hom_C _ _ k) hb hr hn
  have ex : (fun i => e (X i)) = normalized (generic Q) := funext (fun i => eval₂Hom_X' _ _ i)
  have exact' : exactLocus (normalized (generic Q)) := by
    intro f v
    have hv : e (det X f v) = 0 ↔ a (det X f v) = 0 := by
      change det X f v ∈ RingHom.ker e ↔ det X f v ∈ RingHom.ker a
      rw [he,ker_res]
    rw [det_eval,ex,det_eval] at hv
    exact hv.trans (hx f v)
  have hi := GridBars.generic_independence hp hq hs Q hQ hr
  rw [ChartTransfer.rank]
  · simp [Node,ZMod.card]
  · apply jacobian_transfer P e he
    rw [ex]
    exact projection hp hq hr hn exact' hi

end AffinePrime
end
end LiftPrimeScope

section GenericAuditScope
noncomputable section
namespace LegendreMap
theorem genericAffine :
∀ {K : Type} [Field K] {p q : ℕ} [NeZero p] [NeZero q],
  3 ≤ p → 3 ≤ q → ¬ (p = 3 ∧ q = 3) →
  ∀ (P : Ideal (MvPolynomial (Shape.Coord (GridBars.Node p q)) K)) [P.IsPrime],
  P ∈ (AffinePrime.equations p q K).minimalPrimes →
  AffinePrime.exactLocus (AffinePrime.genericPoint P) →
  (AffinePrime.jacobian (AffinePrime.genericPoint P)).rank = p*q
  := by
  intro K inst p q pn qn hp hq hs P ip hP hx
  exact AffinePrime.full_rank hp hq hs P hP hx
end LegendreMap
end
end GenericAuditScope

section StressSizeScope
/-! Equilibrium on the active bipartite graph. At one color the columns
selected at distinct nodes have disjoint coordinate blocks. The two rank
estimates and the capped surface count give a bound on the defect. -/
noncomputable section
namespace Girth
open Module LinearMap
variable {E A V F K : Type} [Fintype E] [Field K]

lemma simultaneous [Infinite K] (W : Submodule K (E → K))
    (h : ∀ e, ∃ w ∈ W, w e ≠ 0) : ∃ w ∈ W, ∀ e, w e ≠ 0 :=
  Module.Dual.exists_forall_mem_ne_zero_of_forall_exists W
    (fun e => LinearMap.proj (R := K) (φ := fun _ : E => K) e) h

def enough (u : E → A) (Z : E → Fin 4 → K) (k : ℕ) : Prop :=
  ∃ t : A → Fin k → E, (∀ i j, u (t i j) = i) ∧
    ∀ i, LinearIndependent K (fun j => Z (t i j))

variable [DecidableEq A]

def balance (u : E → A) (Z : E → Fin 4 → K) : (E → K) →ₗ[K] (A → Fin 4 → K) where
  toFun w := ∑ e, w e • (Pi.single (u e) (Z e) : A → Fin 4 → K)
  map_add' w z := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c w := by
    change (∑ e, (c * w e) • (Pi.single (u e) (Z e) : A → Fin 4 → K)) =
      c • ∑ e, w e • (Pi.single (u e) (Z e) : A → Fin 4 → K)
    simp only [Finset.smul_sum,mul_smul]

lemma at_unit [DecidableEq E] (u : E → A) (Z : E → Fin 4 → K) (e : E) :
    balance u Z (Pi.single e 1) = (Pi.single (u e) (Z e) : A → Fin 4 → K) := by
  change ∑ i : E, (Pi.single e 1 : E → K) i • (Pi.single (u i) (Z i) : A → Fin 4 → K) = _
  rw [Finset.sum_eq_single e]
  · simp
  · intro i _ h
    rw [Pi.single_eq_of_ne h, zero_smul]
  · simp

lemma rank_bound [Fintype A] (u : E → A) (Z : E → Fin 4 → K)
    {k : ℕ} (h : enough u Z k) :
    finrank K (ker (balance u Z)) + k * Fintype.card A ≤ Fintype.card E := by
  classical
  obtain ⟨t,ht,hi⟩ := h
  let M := balance u Z
  let cols : A × Fin k → LinearMap.range M := fun q =>
    M.rangeRestrict (Pi.single (t q.1 q.2) 1)
  have hc (q : A × Fin k) :
      (LinearMap.range M).subtype (cols q) = Pi.single q.1 (Z (t q.1 q.2)) := by
    change balance u Z (Pi.single (t q.1 q.2) 1) = _
    rw [at_unit,ht]
  have independent : LinearIndependent K cols := by
    rw [Fintype.linearIndependent_iff]
    intro c hz
    have hu := congrArg (LinearMap.range M).subtype hz
    simp only [map_sum,map_smul,hc,map_zero,Fintype.sum_prod_type] at hu
    rintro ⟨a,j⟩
    have ha := congrFun hu a
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] at ha
    rw [Finset.sum_eq_single a] at ha
    · simp only [Pi.single_eq_same] at ha
      exact (Fintype.linearIndependent_iff.mp (hi a) (fun i => c (a,i)) ha) j
    · intro i _ h
      simp [Ne.symm h]
    · simp
  have hr := independent.fintype_card_le_finrank
  rw [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] at hr
  have total := M.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at total
  change finrank K (ker M) + k * Fintype.card A ≤ _
  omega

variable [DecidableEq V] [DecidableEq F]

def stresses (v : E → V) (f : E → F) (X : V → Fin 4 → K) (Y : F → Fin 4 → K) :
    Submodule K (E → K) :=
  ker (balance v (Y ∘ f)) ⊓ ker (balance f (X ∘ v))

/-- Euler characteristic for the thickened graph, the two balance counts
and the lower bound on the length of each boundary walk. -/
lemma count (l g h c b m v f d : ℕ) (hl : 12 ≤ l) (hc : 1 ≤ c)
    (hg : h ≤ g) (hpos : 1 ≤ g) (euler : m + 2*c = v + f + 2*h + b)
    (boundary : l*b ≤ 2*m) (points : d + 2*v ≤ m) (faces : d + 3*f ≤ m) :
    (l-2)*d ≤ 2*l*(g-1) := by
  have both : 5*d + 6*(v+f) ≤ 5*m := by omega
  have e : m + 2 ≤ v + f + 2*g + b := by omega
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hpos
  subst l g
  rw [show 12+s-2 = 10+s by omega, show 1+a-1 = a by omega]
  have h₁ := Nat.mul_le_mul_left (12+s) e
  have h₂ := Nat.mul_le_mul_left (10+s) both
  ring_nf at h₁ h₂ boundary ⊢
  omega

lemma upper [Fintype V] [Fintype F] {T : Type} [Fintype T]
    (v : E → V) (f : E → F) (X : V → Fin 4 → K) (Y : F → Fin 4 → K)
    (hv : enough v (Y ∘ f) 2) (hf : enough f (X ∘ v) 3)
    (l g h c : ℕ) (length : T → ℕ) (hl : 12 ≤ l) (hc : 1 ≤ c)
    (hg : h ≤ g) (hpos : 1 ≤ g)
    (euler : Fintype.card E + 2*c = Fintype.card V + Fintype.card F + 2*h + Fintype.card T)
    (total : (∑ t, length t) = 2 * Fintype.card E) (short : ∀ t, l ≤ length t) :
    (l-2) * finrank K (stresses v f X Y) ≤ 2*l*(g-1) := by
  have boundary : l * Fintype.card T ≤ 2 * Fintype.card E := by
    rw [← total,Nat.mul_comm]
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ => l) (g := length) (fun t _ => short t))
  apply count l g h c _ _ _ _ _ hl hc hg hpos euler boundary
  · have le : stresses v f X Y ≤ ker (balance v (Y ∘ f)) := inf_le_left
    exact le_trans (Nat.add_le_add_right (Submodule.finrank_mono le) _) (rank_bound _ _ hv)
  · have le : stresses v f X Y ≤ ker (balance f (X ∘ v)) := inf_le_right
    exact le_trans (Nat.add_le_add_right (Submodule.finrank_mono le) _) (rank_bound _ _ hf)

end Girth
end
end StressSizeScope

section SupportAuditScope
noncomputable section
namespace LegendreMap
theorem supportBound :
(∀ {E K : Type} [Fintype E] [Field K] [Infinite K] (W : Submodule K (E → K)),
  (∀ e, ∃ w ∈ W, w e ≠ 0) → ∃ w ∈ W, ∀ e, w e ≠ 0) ∧
(∀ {E V F T K : Type} [Fintype E] [Fintype V] [Fintype F] [Fintype T]
  [DecidableEq V] [DecidableEq F] [Field K] (v : E → V) (f : E → F)
  (X : V → Fin 4 → K) (Y : F → Fin 4 → K),
  Girth.enough v (Y ∘ f) 2 → Girth.enough f (X ∘ v) 3 →
  ∀ (l g h c : ℕ) (length : T → ℕ),
  12 ≤ l → 1 ≤ c → h ≤ g → 1 ≤ g →
  Fintype.card E + 2*c = Fintype.card V + Fintype.card F + 2*h + Fintype.card T →
  (∑ t, length t) = 2 * Fintype.card E → (∀ t, l ≤ length t) →
  (l-2) * Module.finrank K (Girth.stresses v f X Y) ≤ 2*l*(g-1))
  := by
  constructor
  · intro E K e k inf W h
    exact Girth.simultaneous W h
  · intro E V F T K e v f t dv df k a b X Y hv hf
    exact Girth.upper a b X Y hv hf
end LegendreMap
end
end SupportAuditScope

namespace LegendreMap
theorem principal :
((∀ p q : ℕ, 3 ≤ p → 3 ≤ q →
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
  (l-2) * Module.finrank K (Girth.stresses v f X Y) ≤ 2*l*(g-1)))
    := ⟨classification, components, surface, affine, allRanks, genericAffine, supportBound⟩
end LegendreMap
