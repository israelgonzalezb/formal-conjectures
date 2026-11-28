/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Erdős Problem 503

*Reference:* [erdosproblems.com/503](https://www.erdosproblems.com/503)
-/

@[expose] public section

namespace Erdos503

open scoped EuclideanGeometry

def erdos_503.answer (n : ℕ) : ℕ := sorry

/--
What is the size of the largest $A \subseteq \mathbb{R}^n$ such that every three points from $A$
determine an isosceles triangle? That is, for any three points $x$, $y$, $z$ from $A$, at least two
of the distances $|x - y|$, $|y - z|$, $|x - z|$ are equal.
-/
@[category research open, question value, AMS 51]
theorem erdos_503 (n : ℕ) :
    IsGreatest {(A.ncard) | (A : Set (ℝ^n)) (hA : A.IsIsosceles)} (erdos_503.answer n) := by
  sorry

/--
When $n = 2$, the answer is 6 (due to Kelly [ErKe47] - an alternative proof is given by Kovács [Ko24c]).

[ErKe47] Erdős, Paul and Kelly, L. M., Elementary Problems and Solutions: Solutions: E735. Amer. Math. Monthly (1947), 227-229.
[Ko24c] Z. Kovács, A note on Erdős's mysterious remark. arXiv:2412.05190 (2024).
-/
@[category research solved, AMS 51]
theorem erdos_503.variants.R2 :
    IsGreatest {(A.ncard) | (A : Set ℝ²) (hA : A.IsIsosceles)} 6 := by
  sorry

/--
When $n = 3$, the answer is 8 (due to Croft [Cr62]).

[Cr62] Croft, H. T., $9$-point and $7$-point configurations in $3$-space. Proc. London Math. Soc. (3) (1962), 400-424.
-/
@[category research solved, AMS 51]
theorem erdos_503.variants.R3 :
    IsGreatest {(A.ncard) | (A : Set ℝ³) (hA : A.IsIsosceles)} 8 := by
  sorry

/--
The best upper bound known in general is due to Blokhius [Bl84] who showed that
$$
|A| \leq \binom{n + 2}{2}
$$

[Bl84] Blokhuis, A., Few-distance sets. (1984), iv+70.
-/
@[category research solved, AMS 51]
theorem erdos_503.variants.upper_bound (n : ℕ) :
    ∀ m ∈ {(A.ncard) | (A : Set (ℝ^n)) (hA : A.IsIsosceles)}, m ≤ (n + 2).choose 2 := by
  sorry

/--
Alweiss has observed a lower bound of $\binom{n + 1}{2}$ follows from considering the subset of
$\mathbb{R}^{n + 1}$ formed of all vectors $e_i + e_j$ where $e_i$, $e_j$ are distinct coordinate
vectors. This set can be viewed as a subset of some $\mathbb{R}^n$, and is easily checked to have
the required property.

The bound is stated as the existence of such a set and not as a bound on the `sSup` of the sizes:
in `ℕ` the `sSup` of an unbounded set is `0`, so the latter would also assert that the sizes are
bounded, which is the content of `erdos_503.variants.upper_bound`.
-/
@[category research solved, AMS 51]
theorem erdos_503.variants.lower_bound (n : ℕ) :
    ∃ m ∈ {(A.ncard) | (A : Set (ℝ^n)) (hA : A.IsIsosceles)}, (n + 1).choose 2 ≤ m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨({(0 : ℝ^0)} : Set (ℝ^0)).ncard, ⟨{(0 : ℝ^0)}, ?_, rfl⟩, ?_⟩
    · exact ⟨(Set.singleton_nonempty 0).to_subtype, by simp⟩
    · simp
  let f : (ℝ^(n + 1)) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ i : Fin (n + 1), x i
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [Finset.mul_sum] }
  let V : Submodule ℝ (ℝ^(n + 1)) := LinearMap.ker f
  have hsurj : Function.Surjective f := by
    intro r
    refine ⟨WithLp.toLp 2 (Pi.single 0 r), ?_⟩
    simp [f]
  have hquot : Module.finrank ℝ ((ℝ^(n + 1)) ⧸ V) = 1 := by
    rw [(LinearMap.quotKerEquivOfSurjective f hsurj).finrank_eq, CommSemiring.finrank_self]
  have hdim : Module.finrank ℝ V = n := by
    have htotal := Submodule.finrank_quotient_add_finrank V
    rw [hquot, finrank_euclideanSpace_fin] at htotal
    omega
  let e : V ≃ₗᵢ[ℝ] ℝ^n := ((stdOrthonormalBasis ℝ V).reindex (finCongr hdim)).repr
  let c₁ : ℝ^(n + 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let vec : Finset (Fin (n + 1)) → ℝ^(n + 1) := fun s ↦
    WithLp.toLp 2 (fun i ↦ if i ∈ s then (1 : ℝ) else 0)
  have hsum_c : f c₁ = (n + 1 : ℝ) := by
    simp [f, c₁]
  have hsum_vec : ∀ s : Finset (Fin (n + 1)), f (vec s) = (s.card : ℝ) := by
    intro s
    simp [f, vec]
  have hker : ∀ s : Finset (Fin (n + 1)),
      vec s - ((s.card : ℝ) / (n + 1 : ℝ)) • c₁ ∈ V := by
    intro s
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hsum_vec, hsum_c]
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hn1, sub_self]
  let g : Finset (Fin (n + 1)) → ℝ^n := fun s ↦
    e ⟨vec s - ((s.card : ℝ) / (n + 1 : ℝ)) • c₁, hker s⟩
  let P : Finset (Finset (Fin (n + 1))) := Finset.univ.powersetCard 2
  have hdist_sq : ∀ {s t : Finset (Fin (n + 1))}, s ∈ P → t ∈ P → s ≠ t →
      dist (g s) (g t) ^ 2 = 2 ∨ dist (g s) (g t) ^ 2 = 4 := by
    intro s t hs ht hst
    have hs2 : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
    have ht2 : t.card = 2 := (Finset.mem_powersetCard.mp ht).2
    have hdist_eq : dist (g s) (g t) = dist (vec s) (vec t) := by
      dsimp only [g]
      rw [e.dist_map]
      change dist (vec s - ((s.card : ℝ) / (n + 1 : ℝ)) • c₁)
        (vec t - ((t.card : ℝ) / (n + 1 : ℝ)) • c₁) = dist (vec s) (vec t)
      rw [hs2, ht2]
      exact dist_sub_right _ _ _
    have hsq : dist (g s) (g t) ^ 2 = ∑ i : Fin (n + 1), dist (vec s i) (vec t i) ^ 2 := by
      rw [hdist_eq, PiLp.dist_sq_eq_of_L2]
    have hcoord : ∀ i : Fin (n + 1),
        dist (vec s i) (vec t i) ^ 2 = if i ∈ (s \ t) ∪ (t \ s) then (1 : ℝ) else 0 := by
      intro i
      dsimp only [vec]
      simp only [Finset.mem_union, Finset.mem_sdiff]
      by_cases his : i ∈ s <;> by_cases hit : i ∈ t <;> simp [his, hit]
    have hcard_inter : (s ∩ t).card < 2 := by
      by_contra! hle
      have heq_s : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have heq_t : s ∩ t = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hst (heq_s.symm.trans heq_t)
    have hcard_s := Finset.card_sdiff_add_card_inter s t
    have hcard_t := Finset.card_sdiff_add_card_inter t s
    rw [Finset.inter_comm] at hcard_t
    have hdisj : Disjoint (s \ t) (t \ s) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact (Finset.mem_sdiff.mp hi2).2 (Finset.mem_sdiff.mp hi1).1
    have hsum_card : ∑ i : Fin (n + 1), dist (vec s i) (vec t i) ^ 2 =
        (((s \ t).card + (t \ s).card : ℕ) : ℝ) := by
      simp_rw [hcoord, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.card_union_of_disjoint hdisj]
    rw [hsq, hsum_card]
    have hcases : (s \ t).card + (t \ s).card = 2 ∨ (s \ t).card + (t \ s).card = 4 := by omega
    rcases hcases with h2 | h4
    · left; norm_cast
    · right; norm_cast
  have hinj : Set.InjOn g P := by
    intro s hs t ht hgst
    by_contra hst
    have h0 : dist (g s) (g t) ^ 2 = 0 := by rw [hgst, dist_self]; ring
    rcases hdist_sq hs ht hst with h2 | h4 <;> linarith
  let A : Set (ℝ^n) := ((P.image g : Finset (ℝ^n)) : Set (ℝ^n))
  have hA_card : A.ncard = (n + 1).choose 2 := by
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  have hA_nonempty : A.Nonempty := by
    rw [← Set.ncard_pos (s := A) (Finset.finite_toSet _), hA_card]
    exact Nat.choose_pos (by omega)
  have hA_iso : A.IsIsosceles := by
    refine ⟨hA_nonempty.to_subtype, ?_⟩
    intro p hp q hq r hr h1 h2 h3
    have hpq : p ≠ q := by tauto
    have hpr : p ≠ r := by tauto
    have hqr : q ≠ r := by tauto
    simp only [A, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hp hq hr
    obtain ⟨s, hs, rfl⟩ := hp
    obtain ⟨t, ht, rfl⟩ := hq
    obtain ⟨u, hu, rfl⟩ := hr
    have hst : s ≠ t := fun h ↦ hpq (congrArg g h)
    have hsu : s ≠ u := fun h ↦ hpr (congrArg g h)
    have htu : t ≠ u := fun h ↦ hqr (congrArg g h)
    have d1 := hdist_sq hs ht hst
    have d2 := hdist_sq ht hu htu
    have d3 := hdist_sq hu hs hsu.symm
    rcases d1 with d1' | d1' <;> rcases d2 with d2' | d2' <;> rcases d3 with d3' | d3'
    · left; exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (d1'.trans d2'.symm)
    · left; exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (d1'.trans d2'.symm)
    · right; right; exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (d3'.trans d1'.symm)
    · right; left; exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (d2'.trans d3'.symm)
    · right; left; exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (d2'.trans d3'.symm)
    · right; right; exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (d3'.trans d1'.symm)
    · left; exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (d1'.trans d2'.symm)
    · left; exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (d1'.trans d2'.symm)
  exact ⟨A.ncard, ⟨A, hA_iso, rfl⟩, by omega⟩

end Erdos503
