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
# Erdős Problem 358

*References:*
- [erdosproblems.com/358](https://www.erdosproblems.com/358)
- [Ta26] T. Tao, [Erdős problem 358](https://terrytao.wordpress.com/wp-content/uploads/2026/02/erdos-358-2.pdf) (2026)
-/

@[expose] public section

namespace Erdos358

open Filter Finset

/-
Let $a$ be an infinite sequence of integers. `intervalRepresentations A n` is the set of solutions
to $$n=\sum_{u\leq i\leq v}a_i.$$ where `u` and `v` are positive integers.
-/
def intervalRepresentations (A : ℕ → ℕ) (n : ℕ) : Set (ℕ × ℕ) :=
  {(u, v) | 0 < u ∧ 0 < v ∧ n = ∑ i ∈ Icc u v, A i}

/-
Let $a$ be an infinite sequence of integers. Let $f(n)$ count the number of
solutions to $$n=\sum_{u\leq i\leq v}a_i.$$
-/
noncomputable def f (A : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.card (intervalRepresentations A n)

/-
Let $a$ be an infinite sequence of integers. `intervalRepresentationsNonTrivial A n` is the set of
solutions to $$n=\sum_{u\leq i\leq v}a_i$$ such that the sum has at least two terms.
-/
def intervalRepresentationsNonTrivial (A : ℕ → ℕ) (n : ℕ) : Set (ℕ × ℕ) :=
  {(u, v) | 0 < u ∧ 0 < v ∧ u < v ∧ n = ∑ i ∈ Icc u v, A i}

/-
Let $a$ be an infinite sequence of integers. Let $g(n)$ count the number of
solutions to $$n=\sum_{u\leq i\leq v}a_i.$$ such that the sum has at least two terms.
-/
noncomputable def g (A : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.card (intervalRepresentationsNonTrivial A n)

/--
When $A_n = n$, the function $f$ defined above counts the number of odd divisors of $n$.
-/
@[category textbook, AMS 5 11]
theorem f_id : f id = fun n ↦ #{d ∈ n.divisors | Odd d} := by
  ext n
  dsimp only [f]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.divisors_zero]
    simp only [Finset.filter_empty, Finset.card_empty]
    have hinf : (intervalRepresentations id 0).Infinite := by
      have hsub : Set.range (fun k : ℕ ↦ (k + 2, 1)) ⊆ intervalRepresentations id 0 := by
        rintro _ ⟨k, rfl⟩
        refine ⟨by omega, by omega, ?_⟩
        have hIcc : Icc (k + 2) 1 = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hIcc]
        simp
      have hinj : Function.Injective (fun k : ℕ ↦ (k + 2, 1)) := by
        intro a b hab
        simpa using congrArg Prod.fst hab
      exact (Set.infinite_range_of_injective hinj).mono hsub
    exact @Nat.card_eq_zero_of_infinite _ hinf.to_subtype
  have hsum : ∀ u k : ℕ, 2 * ∑ i ∈ Icc u (u + k), i = (k + 1) * (2 * u + k) := by
    intro u k
    induction k with
    | zero => simp
    | succ k ih =>
      have hIcc : Icc u (u + (k + 1)) = insert (u + k + 1) (Icc u (u + k)) := by
        ext x
        simp only [mem_Icc, mem_insert]
        omega
      have hnot : u + k + 1 ∉ Icc u (u + k) := by
        simp only [mem_Icc]
        omega
      rw [hIcc, sum_insert hnot, Nat.mul_add, ih]
      ring
  have hsum_uv : ∀ {u v : ℕ}, u ≤ v → 2 * ∑ i ∈ Icc u v, i = (v - u + 1) * (u + v) := by
    intro u v huv
    have h := hsum u (v - u)
    have hv : u + (v - u) = v := by omega
    rw [hv] at h
    have h2 : 2 * u + (v - u) = u + v := by omega
    rw [h2] at h
    exact h
  have huv_le : ∀ {u v : ℕ}, (u, v) ∈ intervalRepresentations id n → u ≤ v := by
    rintro u v ⟨_, _, hnv⟩
    by_contra! hlt
    have hIcc : Icc u v = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, sum_empty] at hnv
    exact hn hnv
  let toFun : ↥(intervalRepresentations id n) → ↥{d ∈ n.divisors | Odd d} := fun ⟨⟨u, v⟩, huv⟩ ↦
    let hle : u ≤ v := huv_le huv
    let hprod : (v - u + 1) * (u + v) = 2 * n := by
      have hnv : n = ∑ i ∈ Icc u v, i := by simpa only [id_eq] using huv.2.2
      rw [← hsum_uv hle, ← hnv]
    let a := v - u + 1
    let b := u + v
    let d := if Odd a then a else b
    ⟨d, by
      rw [Finset.mem_filter, Nat.mem_divisors]
      have hpar : (a + b) % 2 = 1 := by dsimp [a, b]; omega
      refine ⟨⟨?_, hn⟩, ?_⟩
      · by_cases ha : Odd a
        · have ha_mod : a % 2 = 1 := Nat.odd_iff.mp ha
          have hb2 : 2 * (b / 2) = b := by omega
          refine ⟨b / 2, ?_⟩
          simp only [d, ha, ↓reduceIte]
          refine (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) ?_).symm
          calc
            2 * (a * (b / 2)) = a * (2 * (b / 2)) := by ring
            _ = a * b := by rw [hb2]
            _ = 2 * n := hprod
        · have ha_mod : a % 2 = 0 := by have := Nat.odd_iff.not.mp ha; omega
          have ha2 : 2 * (a / 2) = a := by omega
          refine ⟨a / 2, ?_⟩
          simp only [d, ha, ↓reduceIte]
          refine (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) ?_).symm
          calc
            2 * (b * (a / 2)) = (2 * (a / 2)) * b := by ring
            _ = a * b := by rw [ha2]
            _ = 2 * n := hprod
      · by_cases ha : Odd a
        · simp [d, ha]
        · have ha_mod : a % 2 = 0 := by have := Nat.odd_iff.not.mp ha; omega
          have hb_odd : Odd b := Nat.odd_iff.mpr (by omega)
          simpa [d, ha] using hb_odd⟩
  let invFun : ↥{d ∈ n.divisors | Odd d} → ↥(intervalRepresentations id n) := fun ⟨d, hd⟩ ↦
    let hd' := Finset.mem_filter.mp hd
    let hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd'.1).1
    let hd_odd : Odd d := hd'.2
    let hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn)
    let q := 2 * (n / d)
    let hdq : d * q = 2 * n := by
      dsimp [q]
      rw [← mul_assoc, mul_comm d 2, mul_assoc, Nat.mul_div_cancel' hd_dvd]
    let hq_pos : 0 < q := by
      dsimp [q]
      exact Nat.mul_pos (by omega) (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd_dvd) hd_pos)
    let hd_mod : d % 2 = 1 := Nat.odd_iff.mp hd_odd
    let hq_mod : q % 2 = 0 := by dsimp [q]; omega
    let a := min d q
    let b := max d q
    let hab_lt : a < b := by dsimp [a, b]; omega
    let hab_pos : 0 < a := by dsimp [a]; omega
    let hab_par : (a + b) % 2 = 1 := by dsimp [a, b]; omega
    let hab_prod : a * b = 2 * n := by
      dsimp [a, b]
      rcases le_total d q with h | h
      · rw [min_eq_left h, max_eq_right h, hdq]
      · rw [min_eq_right h, max_eq_left h, mul_comm, hdq]
    let u := (b - a + 1) / 2
    let v := (a + b - 1) / 2
    ⟨(u, v), by
      have hu : 0 < u := by dsimp [u]; omega
      have hv : 0 < v := by dsimp [v]; omega
      have huv : u ≤ v := by dsimp [u, v]; omega
      have hva : v - u + 1 = a := by dsimp [u, v]; omega
      have huvb : u + v = b := by dsimp [u, v]; omega
      refine ⟨hu, hv, ?_⟩
      simp only [id_eq]
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2)
      rw [hsum_uv huv, hva, huvb, hab_prod]⟩
  let e : ↥(intervalRepresentations id n) ≃ ↥{d ∈ n.divisors | Odd d} :=
    { toFun := toFun
      invFun := invFun
      left_inv := by
        rintro ⟨⟨u, v⟩, huv⟩
        ext
        · change (max _ _ - min _ _ + 1) / 2 = u
          have hle : u ≤ v := huv_le huv
          have hu : 0 < u := huv.1
          have hnv : n = ∑ i ∈ Icc u v, i := by simpa only [id_eq] using huv.2.2
          have hprod : (v - u + 1) * (u + v) = 2 * n := by rw [← hsum_uv hle, ← hnv]
          by_cases ha : Odd (v - u + 1)
          · simp only [ha, ↓reduceIte]
            have hq : 2 * (n / (v - u + 1)) = u + v := by
              apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < v - u + 1)
              have hdvd : (v - u + 1) ∣ n := by
                have hmem := (toFun ⟨(u, v), huv⟩).2
                simp only [toFun, ha, ↓reduceIte, Finset.mem_filter, Nat.mem_divisors] at hmem
                exact hmem.1.1
              calc
                (v - u + 1) * (2 * (n / (v - u + 1)))
                    = 2 * ((v - u + 1) * (n / (v - u + 1))) := by ring
                _ = 2 * n := by rw [Nat.mul_div_cancel' hdvd]
                _ = (v - u + 1) * (u + v) := hprod.symm
            rw [hq]
            omega
          · simp only [ha, ↓reduceIte]
            have hq : 2 * (n / (u + v)) = v - u + 1 := by
              apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < u + v)
              have hdvd : (u + v) ∣ n := by
                have hmem := (toFun ⟨(u, v), huv⟩).2
                simp only [toFun, ha, ↓reduceIte, Finset.mem_filter, Nat.mem_divisors] at hmem
                exact hmem.1.1
              calc
                (u + v) * (2 * (n / (u + v)))
                    = 2 * ((u + v) * (n / (u + v))) := by ring
                _ = 2 * n := by rw [Nat.mul_div_cancel' hdvd]
                _ = (u + v) * (v - u + 1) := by rw [← hprod, mul_comm]
            rw [hq]
            omega
        · change (min _ _ + max _ _ - 1) / 2 = v
          have hle : u ≤ v := huv_le huv
          have hu : 0 < u := huv.1
          have hnv : n = ∑ i ∈ Icc u v, i := by simpa only [id_eq] using huv.2.2
          have hprod : (v - u + 1) * (u + v) = 2 * n := by rw [← hsum_uv hle, ← hnv]
          by_cases ha : Odd (v - u + 1)
          · simp only [ha, ↓reduceIte]
            have hq : 2 * (n / (v - u + 1)) = u + v := by
              apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < v - u + 1)
              have hdvd : (v - u + 1) ∣ n := by
                have hmem := (toFun ⟨(u, v), huv⟩).2
                simp only [toFun, ha, ↓reduceIte, Finset.mem_filter, Nat.mem_divisors] at hmem
                exact hmem.1.1
              calc
                (v - u + 1) * (2 * (n / (v - u + 1)))
                    = 2 * ((v - u + 1) * (n / (v - u + 1))) := by ring
                _ = 2 * n := by rw [Nat.mul_div_cancel' hdvd]
                _ = (v - u + 1) * (u + v) := hprod.symm
            rw [hq]
            omega
          · simp only [ha, ↓reduceIte]
            have hq : 2 * (n / (u + v)) = v - u + 1 := by
              apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < u + v)
              have hdvd : (u + v) ∣ n := by
                have hmem := (toFun ⟨(u, v), huv⟩).2
                simp only [toFun, ha, ↓reduceIte, Finset.mem_filter, Nat.mem_divisors] at hmem
                exact hmem.1.1
              calc
                (u + v) * (2 * (n / (u + v)))
                    = 2 * ((u + v) * (n / (u + v))) := by ring
                _ = 2 * n := by rw [Nat.mul_div_cancel' hdvd]
                _ = (u + v) * (v - u + 1) := by rw [← hprod, mul_comm]
            rw [hq]
            omega
      right_inv := by
        rintro ⟨d, hd⟩
        ext
        have hto : ∀ x : ↥(intervalRepresentations id n), ((toFun x : ℕ)) =
            if Odd (x.1.2 - x.1.1 + 1) then x.1.2 - x.1.1 + 1 else x.1.1 + x.1.2 :=
          fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        have hinv1 : (invFun ⟨d, hd⟩).1.1 = (max d (2 * (n / d)) - min d (2 * (n / d)) + 1) / 2 := rfl
        have hinv2 : (invFun ⟨d, hd⟩).1.2 = (min d (2 * (n / d)) + max d (2 * (n / d)) - 1) / 2 := rfl
        rw [hto (invFun ⟨d, hd⟩), hinv1, hinv2]
        have hd' := Finset.mem_filter.mp hd
        have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd'.1).1
        have hd_odd : Odd d := hd'.2
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn)
        set q := 2 * (n / d)
        have hq_pos : 0 < q :=
          Nat.mul_pos (by omega) (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd_dvd) hd_pos)
        have hd_mod : d % 2 = 1 := Nat.odd_iff.mp hd_odd
        have hq_mod : q % 2 = 0 := by dsimp [q]; omega
        have hlt_or : d < q ∨ q < d := by omega
        rcases hlt_or with hlt | hlt
        · have hmin : min d q = d := min_eq_left hlt.le
          have hmax : max d q = q := max_eq_right hlt.le
          have hva : (d + q - 1) / 2 - (q - d + 1) / 2 + 1 = d := by omega
          have huvb : (q - d + 1) / 2 + (d + q - 1) / 2 = q := by omega
          rw [hmin, hmax, hva]
          simp [hd_odd]
        · have hmin : min d q = q := min_eq_right hlt.le
          have hmax : max d q = d := max_eq_left hlt.le
          have hva : (q + d - 1) / 2 - (d - q + 1) / 2 + 1 = q := by omega
          have huvb : (d - q + 1) / 2 + (q + d - 1) / 2 = d := by omega
          have hnot_odd : ¬ Odd q := by rw [Nat.odd_iff]; omega
          rw [hmin, hmax, hva, huvb]
          simp [hnot_odd] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

set_option linter.style.formal_proof_palomar false in
/--
Let $A=\{a_1 < \cdots\}$ be an infinite sequence of integers. Let $f(n)$ count the number of
solutions to $$n=\sum_{u\leq i\leq v}a_i.$$
Is there such an $A$ for which $f(n)\to \infty$ as $n\to \infty$?

Tao [Ta26] constructed such a sequence with $f(n) \gg \log n$ for all sufficiently large $n$.
-/
@[category research solved, question, AMS 5 11, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/1268917deaaaa0d674f651287027baa26cea9920/src/latest/ErdosProblems/Erdos358.lean#L9111"]
theorem erdos_358.parts.i :
    ∃ A, StrictMono A ∧ atTop.Tendsto (f A) atTop := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Let $A=\{a_1 < \cdots\}$ be an infinite sequence of integers. Let $f(n)$ count the number of
solutions to $$n=\sum_{u\leq i\leq v}a_i.$$
Is there an $A$ such that $f(n)\geq 2$ for all large $n$?

This also follows from Tao's construction with $f(n) \gg \log n$ [Ta26].
-/
@[category research solved, question, AMS 5 11, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/1268917deaaaa0d674f651287027baa26cea9920/src/latest/ErdosProblems/Erdos358.lean#L9115"]
theorem erdos_358.parts.ii :
    ∃ A, StrictMono A ∧ ∀ᶠ n in atTop, 2 ≤ f A n := by
  sorry

/--
When $A =\{a_1 < \cdots\}$ corresponds to the set of primes, it is conjectured that the
$\limsup$ of the number of representations $$n=\sum_{u\leq i\leq v}a_i$$ is infinite.
-/
@[category research open, AMS 5 11]
theorem erdos_358.variants.prime_set :
    atTop.limsup (fun n ↦ (f (Nat.nth Nat.Prime) n : ℕ∞)) = ⊤ := by
  sorry

/--
When $A =\{a_1 < \cdots\}$ corresponds to the set of primes, it is conjectured that the set of
numbers $n$ that have representations $$n=\sum_{u\leq i\leq v}a_i$$ has positive upper density.
-/
@[category research open, AMS 5 11]
theorem erdos_358.variants.prime_set_density_representation :
    0 < {n : ℕ | intervalRepresentations (Nat.nth Nat.Prime) n |>.Nonempty}.upperDensity := by
  sorry

/--
If $A$ is strictly increasing then any $n > 0$ has at most one representation
$$n=\sum_{u\leq i\leq v}a_i$$ with a single term, so discarding the single-term representations
loses at most one solution.
-/
@[category API, AMS 5 11]
theorem one_le_g_of_two_le_f {A : ℕ → ℕ} (hA : StrictMono A) {n : ℕ} (hn : 0 < n)
    (hf : 2 ≤ f A n) : 1 ≤ g A n := by
  classical
  have hfin : (intervalRepresentations A n).Finite := by
    rcases Set.finite_or_infinite (intervalRepresentations A n) with h | h
    · exact h
    · rw [f, @Nat.card_eq_zero_of_infinite _ h.to_subtype] at hf
      omega
  have hsub : intervalRepresentationsNonTrivial A n ⊆ intervalRepresentations A n := by
    rintro ⟨u, v⟩ hr
    simp only [intervalRepresentationsNonTrivial, Set.mem_ofPred_eq] at hr
    simp only [intervalRepresentations, Set.mem_ofPred_eq]
    exact ⟨hr.1, hr.2.1, hr.2.2.2⟩
  refine (Set.ncard_pos (hfin.subset hsub)).mpr ?_
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  -- Without a representation of length at least two, every representation is a single term.
  have key : ∀ r ∈ intervalRepresentations A n, r.1 = r.2 ∧ A r.1 = n := by
    rintro ⟨u, v⟩ hr
    simp only [intervalRepresentations, Set.mem_ofPred_eq] at hr
    obtain ⟨hu, hv, hsum⟩ := hr
    have hle : u ≤ v := by
      by_contra hc
      rw [Finset.Icc_eq_empty hc, Finset.sum_empty] at hsum
      omega
    have huv : u = v := by
      rcases eq_or_lt_of_le hle with h | h
      · exact h
      · exact absurd (Set.eq_empty_iff_forall_notMem.mp hempty (u, v)
          (by simp only [intervalRepresentationsNonTrivial, Set.mem_ofPred_eq]
              exact ⟨hu, hv, h, hsum⟩)) (by simp)
    subst huv
    exact ⟨rfl, by simpa using hsum.symm⟩
  -- Injectivity of `A` then makes that single term unique, contradicting `2 ≤ f A n`.
  have := hfin.to_subtype
  obtain ⟨p, hp, q, hq, hpq⟩ := Set.one_lt_ncard_iff_nontrivial.mp hf
  obtain ⟨hp₁, hpn⟩ := key p hp
  obtain ⟨hq₁, hqn⟩ := key q hq
  exact hpq (Prod.ext (hA.injective (hpn.trans hqn.symm))
    (by rw [← hp₁, ← hq₁]; exact hA.injective (hpn.trans hqn.symm)))

/--
In [ErGr80] Erdős and Graham further asked whether there is an $A$ with $f(n)\geq 1$ for all
large $n$. Egami observed that this holds trivially for $a_n=n$, so they may have intended to
count only those representations $$n=\sum_{u\leq i\leq v}a_i$$ that use at least two consecutive
terms, which is what $g$ counts.

This follows from Tao's construction [Ta26], which gives $f(n)\gg\log n$: see
`erdos_358.parts.ii` and `one_le_g_of_two_le_f`.
-/
@[category research solved, AMS 5 11]
theorem erdos_358.variants.one_le :
    ∃ A, StrictMono A ∧ ∀ᶠ n in atTop, 1 ≤ g A n := by
  obtain ⟨A, hA, hf⟩ := erdos_358.parts.ii
  refine ⟨A, hA, ?_⟩
  filter_upwards [hf, eventually_gt_atTop 0] with n hn hn₀
  exact one_le_g_of_two_le_f hA hn₀ hn


end Erdos358
