/-
Copyright 2026 The Formal Conjectures Authors.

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
# Erdős Problem 770

*References:*
 - [erdosproblems.com/770](https://www.erdosproblems.com/770)
 - [Er49d] Erdös, P. "On the strong law of large numbers." Transactions of the American Mathematical
    Society 67.1 (1949): 51-56.
 - [Ma66] Matsuyama, Noboru. "On the strong law of large numbers." Tohoku Mathematical Journal,
    Second Series 18.3 (1966): 259-269.
-/

@[expose] public section

open Set ENat Filter

namespace Erdos770


/-- Let $h n$ be the minimal number such that $2 ^ n - 1, \dots, h(n) ^ n - 1$
are collectively coprime. -/
noncomputable def h (n : ℕ) : ℕ∞ := sInf {m | 2 < m ∧
  ((Finset.Icc 2 m.toNat).image fun i => (i ^ n - 1)).gcd id = 1}

/-- `n + 1` is prime iff `h n = n + 1`. This is described as 'easy to see' in [Er74b]. -/
@[category textbook, AMS 11]
theorem Nat.Prime.h_eq_add_one {n : ℕ} (hn : 2 < n) : h n = n + 1 ↔ (n + 1).Prime := by
  have hgcd : ∀ k : ℕ, n ≤ k → ((k = n ∧ ¬ (n + 1).Prime) ∨ n + 1 ≤ k) →
      ((Finset.Icc 2 k).image fun i ↦ i ^ n - 1).gcd id = 1 := by
    intro k hk hcond
    set g := ((Finset.Icc 2 k).image fun i ↦ i ^ n - 1).gcd id
    by_contra hg1
    set q := g.minFac
    have hq : q.Prime := Nat.minFac_prime hg1
    have hqg : q ∣ g := Nat.minFac_dvd g
    have hdvd : ∀ i ∈ Finset.Icc 2 k, q ∣ i ^ n - 1 := fun i hi ↦
      hqg.trans (Finset.gcd_dvd (Finset.mem_image_of_mem _ hi))
    have hk_lt : k < q := by
      by_contra! hqk
      have hq_mem : q ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨hq.two_le, hqk⟩
      have hq_dvd_sub : q ∣ q ^ n - 1 := hdvd q hq_mem
      have hq_dvd_pow : q ∣ q ^ n := dvd_pow_self q (by omega)
      have hq_pos_pow : 1 ≤ q ^ n := Nat.one_le_pow n q hq.pos
      have h1 : q ∣ 1 := (Nat.dvd_add_right hq_dvd_sub).mp (by rwa [Nat.sub_add_cancel hq_pos_pow])
      exact hq.not_dvd_one h1
    have hnp_lt : n + 1 < q := by
      rcases hcond with ⟨_, hnp⟩ | hle
      · have hne : q ≠ n + 1 := fun heq ↦ hnp (heq ▸ hq)
        omega
      · omega
    have hi_pow : ∀ i ∈ Finset.Icc 2 n, (i : ZMod q) ^ n = 1 := by
      intro i hi
      have hi_bounds := Finset.mem_Icc.mp hi
      have hi_k : i ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨hi_bounds.1, hi_bounds.2.trans hk⟩
      have hi_dvd : q ∣ i ^ n - 1 := hdvd i hi_k
      have hi_ge : 1 ≤ i ^ n := Nat.one_le_pow n i (by omega)
      have h0 : ((i ^ n - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (i ^ n - 1) q).mpr hi_dvd
      rw [Nat.cast_sub hi_ge, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
      exact h0
    have hall : ∀ i ∈ Finset.Icc 1 (n + 1), (i : ZMod q) ^ n = 1 := by
      intro i hi
      have hi_bounds := Finset.mem_Icc.mp hi
      rcases eq_or_lt_of_le hi_bounds.1 with rfl | hi2
      · simp
      rcases eq_or_lt_of_le hi_bounds.2 with rfl | hin
      · rcases hcond with ⟨_, hnp⟩ | hle
        · set a := (n + 1).minFac
          set b := (n + 1) / a
          have ha_prime : a.Prime := Nat.minFac_prime (by omega)
          have ha_dvd : a ∣ n + 1 := Nat.minFac_dvd (n + 1)
          have ha_lt : a < n + 1 :=
            lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq ↦ hnp (heq ▸ ha_prime))
          have hab : a * b = n + 1 := Nat.mul_div_cancel' ha_dvd
          have ha_mem : a ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨ha_prime.two_le, by omega⟩
          have hb_two : 2 ≤ b := by
            by_contra! hb1
            have : a * b ≤ a * 1 := Nat.mul_le_mul_left a (by omega)
            omega
          have hb_le : b ≤ n := by
            have : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha_prime.two_le
            omega
          have hb_mem : b ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨hb_two, hb_le⟩
          calc
            ((n + 1 : ℕ) : ZMod q) ^ n = (((a * b : ℕ) : ZMod q)) ^ n := by rw [hab]
            _ = ((a : ZMod q) * (b : ZMod q)) ^ n := by rw [Nat.cast_mul]
            _ = (a : ZMod q) ^ n * (b : ZMod q) ^ n := mul_pow _ _ _
            _ = 1 * 1 := by rw [hi_pow a ha_mem, hi_pow b hb_mem]
            _ = 1 := one_mul 1
        · have hn1_mem : n + 1 ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨by omega, hle⟩
          have hn1_dvd : q ∣ (n + 1) ^ n - 1 := hdvd (n + 1) hn1_mem
          have hn1_ge : 1 ≤ (n + 1) ^ n := Nat.one_le_pow n (n + 1) (by omega)
          have h0 : (((n + 1) ^ n - 1 : ℕ) : ZMod q) = 0 :=
            (ZMod.natCast_eq_zero_iff ((n + 1) ^ n - 1) q).mpr hn1_dvd
          rw [Nat.cast_sub hn1_ge, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
          exact h0
      · exact hi_pow i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have : Fact q.Prime := ⟨hq⟩
    set s : Finset (ZMod q) := (Finset.Icc 1 (n + 1)).image (Nat.cast : ℕ → ZMod q)
    have hinj : Set.InjOn (Nat.cast : ℕ → ZMod q) (Finset.Icc 1 (n + 1)) := by
      intro x hx y hy hxy
      have hx' : x < q := lt_of_le_of_lt (Finset.mem_Icc.mp hx).2 hnp_lt
      have hy' : y < q := lt_of_le_of_lt (Finset.mem_Icc.mp hy).2 hnp_lt
      have hv := congrArg ZMod.val hxy
      rwa [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] at hv
    have hs_card : s.card = n + 1 := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
      omega
    have hs_sub : s.val ⊆ Polynomial.nthRoots n (1 : ZMod q) := by
      intro z hz
      rw [Finset.mem_val, Finset.mem_image] at hz
      obtain ⟨i, hi, rfl⟩ := hz
      exact (Polynomial.mem_nthRoots (by omega : 0 < n)).mpr (hall i hi)
    have hle_card : s.card ≤ (Polynomial.nthRoots n (1 : ZMod q)).card :=
      Multiset.card_le_card ((Multiset.le_iff_subset s.nodup).mpr hs_sub)
    have hroots := Polynomial.card_nthRoots n (1 : ZMod q)
    omega
  constructor
  · intro hh
    by_contra hnp
    have hmem : (n : ℕ∞) ∈ {m | 2 < m ∧ ((Finset.Icc 2 m.toNat).image fun i ↦ i ^ n - 1).gcd id = 1} := by
      refine ⟨by exact_mod_cast hn, ?_⟩
      simpa using hgcd n le_rfl (Or.inl ⟨rfl, hnp⟩)
    have hle : h n ≤ (n : ℕ∞) := sInf_le hmem
    rw [hh] at hle
    have hle' : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by simpa [ENat.natCast_add] using hle
    have : n + 1 ≤ n := by exact_mod_cast hle'
    omega
  · intro hp
    refine le_antisymm ?_ ?_
    · apply sInf_le
      refine ⟨by exact_mod_cast (by omega : 2 < n + 1), ?_⟩
      have hto : ((n : ℕ∞) + 1).toNat = n + 1 := by
        rw [← ENat.natCast_one, ← ENat.natCast_add, ENat.toNat_natCast]
      rw [hto]
      exact hgcd (n + 1) (by omega) (Or.inr le_rfl)
    · apply le_sInf
      intro m hm
      by_contra! hm_lt
      cases m with
      | top =>
        have : ¬ ((⊤ : ℕ∞) < (n : ℕ∞) + 1) := not_top_lt
        exact this hm_lt
      | coe k =>
        have hlt_n1 : k < n + 1 := by
          have : ((k : ℕ) : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := by simpa [ENat.natCast_add] using hm_lt
          exact_mod_cast this
        have hkgcd : ((Finset.Icc 2 k).image fun i ↦ i ^ n - 1).gcd id = 1 := by
          simpa using hm.2
        have hdvd_n1 : n + 1 ∣ ((Finset.Icc 2 k).image fun i ↦ i ^ n - 1).gcd id := by
          refine Finset.dvd_gcd fun x hx ↦ ?_
          rw [Finset.mem_image] at hx
          obtain ⟨i, hi, rfl⟩ := hx
          have hi_bounds := Finset.mem_Icc.mp hi
          have hi_pos : 0 < i := by omega
          have hi_lt : i < n + 1 := by omega
          have : Fact (n + 1).Prime := ⟨hp⟩
          have hi_ne : (i : ZMod (n + 1)) ≠ 0 := by
            intro h0
            have hdvd := (ZMod.natCast_eq_zero_iff i (n + 1)).mp h0
            have := Nat.le_of_dvd hi_pos hdvd
            omega
          have hflt := ZMod.pow_card_sub_one_eq_one hi_ne
          rw [Nat.add_sub_cancel] at hflt
          have hi_ge : 1 ≤ i ^ n := Nat.one_le_pow n i hi_pos
          apply (ZMod.natCast_eq_zero_iff (i ^ n - 1) (n + 1)).mp
          rw [Nat.cast_sub hi_ge, Nat.cast_pow, Nat.cast_one, hflt, sub_self]
        rw [hkgcd] at hdvd_n1
        exact hp.not_dvd_one hdvd_n1

/-- For odd `n`, the values of `h n` form an unbounded set.
This is described as 'easy to see' in [Er74b]. -/
@[category textbook, AMS 11]
theorem erdos_770.variants.odd_h_unbounded : Unbounded (· ≤ ·) (ENat.toNat '' (h '' Odd)):= by
  sorry


/-- For every prime `p`, does the density of integers with `h n = p` exist? -/
@[category research open, question, AMS 11]
theorem erdos_770.parts.i : ∀ p : ℕ, p.Prime → ∃ a, HasDensity {n | h n = p} a := by
  sorry

/-- Does `liminf h n = ∞`? -/
@[category research open, question, AMS 11]
theorem erdos_770.parts.ii : liminf h atTop = ⊤ := by
  sorry

/-- Is it true that if `p` is the greatest prime such that `p - 1 ∣ n` and `p > n ^ ε`, then
`h n = p`? -/
@[category research open, question, AMS 11]
theorem erdos_770.parts.iii : ∀ ε > 0, ∀ᶠ n in atTop,
    let p := sSup {m : ℕ | m.Prime ∧ m - 1 ∣ n}
    p > (n : ℝ) ^ (ε : ℝ) → h n = p := by
  sorry

/-- It is probably true that `h n = 3` for infinitely many `n`. -/
@[category research open, AMS 11]
theorem erdos_770.variants.three : {n | h n = 3}.Infinite := by
  sorry

end Erdos770
