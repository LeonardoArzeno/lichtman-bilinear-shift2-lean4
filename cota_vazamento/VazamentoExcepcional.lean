/-
# A parte excepcional do vazamento: crivo superior sobre primos deslocados   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".
  Cota de Σ_{A < n ≤ 2A} Λ(n)·[k | n+2]·crivo_S(n+2) (Lichtman, Lema 4.1, versão para primos deslocados),
  com Bombieri–Vinogradov para primos (PaperLib, formal) e Mertens explícito (PaperLib, formal).

O QUE ESTÁ PROVADO (sem hipótese)
  * `psi_bloco`       : |Σ_{A<n≤2A, d | n+2} Λ(n) − A/φ(d)| ≤ 2·erroClasse(2A, d).
  * `crivo_superior`  : Σ_{A<n≤2A, k | n+2} Λ(n)·crivo_S(n+2)
                          ≤ (A/φ(k))·(soma alternada truncada em 1/φ(∏T')) + 2·Σ_{T'} erroClasse(2A, k∏T').
  * `alternada_le`    : soma alternada truncada + termo de ordem R+1 ≤ ∏(1 − x_p) + 4 s^{R+1}/(R+1)!.
  * `soma_inv_Pint`   : Σ_{p ∈ P_j} 1/p ≥ ln 2 − 30/λ_j  (Mertens explícito da PaperLib).
-/
import VazamentoTipoI
import PaperLib.NumberTheory.Probabilistic.Core.TuranKubiliusInequality
import Mathlib.Tactic

open Filter MostradoresEHLonga

namespace CotaDoVazamento

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-! ## 1. Primos numa classe, num bloco -/

theorem lamClasse_eq (d n : ℕ) : lamClasse d n = if d ∣ n + 2 then Λ n else 0 := by
  unfold lamClasse
  by_cases h : d ∣ n + 2
  · rw [ite_eq_left ((classe_iff_dvd d n).mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((classe_iff_dvd d n).mp h')), ite_eq_right h]

theorem psi_bloco {A d : ℕ} (hA : 2 ≤ A) :
    |∑ n ∈ Finset.Ioc A (2 * A), (if d ∣ n + 2 then Λ n else 0) - (A : ℝ) / d.totient|
      ≤ 2 * erroClasse (2 * (A : ℝ)) d := by
  have e1 : ∑ n ∈ Finset.Ioc A (2 * A), (if d ∣ n + 2 then Λ n else 0)
      = parcial (lamClasse d) (2 * A) - parcial (lamClasse d) A := by
    unfold parcial
    rw [Icc_um_eq_Ioc, Icc_um_eq_Ioc, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le A)
      (by omega : A ≤ 2 * A)]
    simp only [lamClasse_eq]
    ring
  rw [e1, parcial_lamClasse, parcial_lamClasse]
  push_cast
  have hAr : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have h1 := erro_pontual (x := 2 * (A : ℝ)) (q := d) (t := 2 * (A : ℝ)) (by linarith) le_rfl
  have h2 := erro_pontual (x := 2 * (A : ℝ)) (q := d) (t := (A : ℝ)) hAr (by linarith)
  have e2 : Chebyshev.psiIntMod (2 * (A : ℝ)) d (-2) - Chebyshev.psiIntMod (A : ℝ) d (-2)
      - (A : ℝ) / d.totient
      = (Chebyshev.psiIntMod (2 * (A : ℝ)) d (-2) - 2 * (A : ℝ) / d.totient)
        - (Chebyshev.psiIntMod (A : ℝ) d (-2) - (A : ℝ) / d.totient) := by ring
  rw [e2]
  calc _ ≤ |Chebyshev.psiIntMod (2 * (A : ℝ)) d (-2) - 2 * (A : ℝ) / d.totient|
        + |Chebyshev.psiIntMod (A : ℝ) d (-2) - (A : ℝ) / d.totient| := abs_sub _ _
    _ ≤ _ := by linarith

/-! ## 2. Cota superior de crivo -/

theorem crivo_ub {α x : ℝ} (S : Finset ℕ) (hPS : ∀ p ∈ S.biUnion (Pint α x), p.Prime) (N R : ℕ) :
    crivo α x S N ≤ ∑ T' ∈ (S.biUnion (Pint α x)).powerset with T'.card ≤ R,
        (-1 : ℝ) ^ T'.card * (if (∏ p ∈ T', p) ∣ N then 1 else 0)
      + ∑ T' ∈ (S.biUnion (Pint α x)).powerset with T'.card = R + 1,
        (if (∏ p ∈ T', p) ∣ N then (1 : ℝ) else 0) := by
  rw [crivo_eq]
  have := bonf_dvd (S.biUnion (Pint α x)) hPS N R
  have h := (abs_le.mp this).2
  linarith

theorem totient_prod_primos {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    ((∏ p ∈ T, p).totient : ℝ) = ∏ p ∈ T, ((p : ℝ) - 1) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T haT ih =>
    rw [Finset.prod_insert haT, Finset.prod_insert haT]
    have ha := hT a (Finset.mem_insert_self a T)
    have hT' : ∀ p ∈ T, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ T, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes ha (hT' p hp)).mpr (fun h => haT (h ▸ hp))
    rw [Nat.totient_mul hcop, Nat.totient_prime ha]
    push_cast [ha.one_le]
    rw [ih hT']

theorem crivo_superior {α x : ℝ} (S : Finset ℕ)
    (hPS : ∀ p ∈ S.biUnion (Pint α x), p.Prime ∧ 2 < p)
    {A k : ℕ} (hA : 2 ≤ A) (hk : 1 ≤ k) (hkPS : ∀ p ∈ S.biUnion (Pint α x), ¬ p ∣ k) (R : ℕ) :
    ∑ n ∈ Finset.Ioc A (2 * A), (if k ∣ n + 2 then Λ n * crivo α x S (n + 2) else 0)
      ≤ (A : ℝ) / k.totient *
          (∑ T' ∈ (S.biUnion (Pint α x)).powerset with T'.card ≤ R,
              (-1 : ℝ) ^ T'.card * ∏ p ∈ T', (1 / ((p : ℝ) - 1))
            + ∑ T' ∈ (S.biUnion (Pint α x)).powerset with T'.card = R + 1,
              ∏ p ∈ T', (1 / ((p : ℝ) - 1)))
        + 2 * ∑ T' ∈ (S.biUnion (Pint α x)).powerset with T'.card ≤ R + 1,
            2 * erroClasse (2 * (A : ℝ)) (k * ∏ p ∈ T', p) := by
  set PS := S.biUnion (Pint α x)
  have hPSp : ∀ p ∈ PS, p.Prime := fun p hp => (hPS p hp).1
  -- [k | N][∏T' | N] = [k∏T' | N]
  have hcop : ∀ T' ∈ PS.powerset, Nat.Coprime k (∏ p ∈ T', p) := by
    intro T' hT'
    apply Nat.Coprime.prod_right
    intro p hp
    have hp' := Finset.mem_powerset.mp hT' hp
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (hPSp p hp')).mpr (hkPS p hp'))
  have hdd : ∀ T' ∈ PS.powerset, ∀ N, (k ∣ N ∧ (∏ p ∈ T', p) ∣ N) ↔ k * (∏ p ∈ T', p) ∣ N := by
    intro T' hT' N
    constructor
    · rintro ⟨h1, h2⟩; exact (hcop T' hT').mul_dvd_of_dvd_of_dvd h1 h2
    · intro h; exact ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩
  -- termo a termo
  have hterm : ∀ n ∈ Finset.Ioc A (2 * A),
      (if k ∣ n + 2 then Λ n * crivo α x S (n + 2) else 0)
        ≤ ∑ T' ∈ PS.powerset with T'.card ≤ R, (-1 : ℝ) ^ T'.card *
            (if k * (∏ p ∈ T', p) ∣ n + 2 then Λ n else 0)
          + ∑ T' ∈ PS.powerset with T'.card = R + 1,
            (if k * (∏ p ∈ T', p) ∣ n + 2 then Λ n else 0) := by
    intro n _
    by_cases hkn : k ∣ n + 2
    · rw [ite_eq_left hkn]
      have hub := crivo_ub S hPSp (n + 2) R
      have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
      have e1 : ∑ T' ∈ PS.powerset with T'.card ≤ R, (-1 : ℝ) ^ T'.card *
            (if k * (∏ p ∈ T', p) ∣ n + 2 then Λ n else 0)
          = Λ n * ∑ T' ∈ PS.powerset with T'.card ≤ R, (-1 : ℝ) ^ T'.card *
            (if (∏ p ∈ T', p) ∣ n + 2 then 1 else 0) := by
        rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun T' hT' => ?_
        by_cases hc : T'.card ≤ R
        · rw [ite_eq_left hc, ite_eq_left hc]
          by_cases h3 : (∏ p ∈ T', p) ∣ n + 2
          · rw [ite_eq_left ((hdd T' hT' _).mp ⟨hkn, h3⟩), ite_eq_left h3]; ring
          · rw [ite_eq_right (fun h => h3 ((hdd T' hT' _).mpr h).2), ite_eq_right h3]; ring
        · rw [ite_eq_right hc, ite_eq_right hc]
      have e2 : ∑ T' ∈ PS.powerset with T'.card = R + 1,
            (if k * (∏ p ∈ T', p) ∣ n + 2 then Λ n else 0)
          = Λ n * ∑ T' ∈ PS.powerset with T'.card = R + 1,
            (if (∏ p ∈ T', p) ∣ n + 2 then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun T' hT' => ?_
        by_cases hc : T'.card = R + 1
        · rw [ite_eq_left hc, ite_eq_left hc]
          by_cases h3 : (∏ p ∈ T', p) ∣ n + 2
          · rw [ite_eq_left ((hdd T' hT' _).mp ⟨hkn, h3⟩), ite_eq_left h3]; ring
          · rw [ite_eq_right (fun h => h3 ((hdd T' hT' _).mpr h).2), ite_eq_right h3]; ring
        · rw [ite_eq_right hc, ite_eq_right hc]
      rw [e1, e2, ← mul_add]
      exact mul_le_mul_of_nonneg_left hub hΛ
    · rw [ite_eq_right hkn]
      have h0 : ∀ T', ¬ k * (∏ p ∈ T', p) ∣ n + 2 :=
        fun T' h => hkn ((dvd_mul_right k _).trans h)
      simp [h0]
  -- cada classe
  have hclass : ∀ T' ∈ PS.powerset,
      ∑ n ∈ Finset.Ioc A (2 * A), (if k * (∏ p ∈ T', p) ∣ n + 2 then Λ n else 0)
        = (A : ℝ) / k.totient * ∏ p ∈ T', (1 / ((p : ℝ) - 1))
          + (∑ n ∈ Finset.Ioc A (2 * A), (if k * (∏ p ∈ T', p) ∣ n + 2 then Λ n else 0)
            - (A : ℝ) / (k * ∏ p ∈ T', p).totient) := by
    intro T' hT'
    have hT'p : ∀ p ∈ T', p.Prime := fun p hp => hPSp p (Finset.mem_powerset.mp hT' hp)
    rw [Nat.totient_mul (hcop T' hT')]
    push_cast
    rw [totient_prod_primos hT'p]
    have hk0 : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hp0 : ∀ p ∈ T', (0 : ℝ) < (p : ℝ) - 1 := by
      intro p hp
      have := (hT'p p hp).two_le
      have : (2 : ℝ) ≤ p := by exact_mod_cast this
      linarith
    have hprod : (0 : ℝ) < ∏ p ∈ T', ((p : ℝ) - 1) := Finset.prod_pos hp0
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
    field_simp
    ring
  have herr : ∀ T' ∈ PS.powerset,
      |∑ n ∈ Finset.Ioc A (2 * A), (if k * (∏ p ∈ T', p) ∣ n + 2 then Λ n else 0)
        - (A : ℝ) / (k * ∏ p ∈ T', p).totient| ≤ 2 * erroClasse (2 * (A : ℝ)) (k * ∏ p ∈ T', p) :=
    fun T' _ => psi_bloco hA
  calc ∑ n ∈ Finset.Ioc A (2 * A), (if k ∣ n + 2 then Λ n * crivo α x S (n + 2) else 0)
      ≤ ∑ n ∈ Finset.Ioc A (2 * A), (∑ T' ∈ PS.powerset with T'.card ≤ R, (-1 : ℝ) ^ T'.card *
            (if k * (∏ p ∈ T', p) ∣ n + 2 then Λ n else 0)
          + ∑ T' ∈ PS.powerset with T'.card = R + 1,
            (if k * (∏ p ∈ T', p) ∣ n + 2 then Λ n else 0)) := Finset.sum_le_sum hterm
    _ = ∑ T' ∈ PS.powerset with T'.card ≤ R, (-1 : ℝ) ^ T'.card *
            ∑ n ∈ Finset.Ioc A (2 * A), (if k * (∏ p ∈ T', p) ∣ n + 2 then Λ n else 0)
          + ∑ T' ∈ PS.powerset with T'.card = R + 1,
            ∑ n ∈ Finset.Ioc A (2 * A), (if k * (∏ p ∈ T', p) ∣ n + 2 then Λ n else 0) := by
        rw [Finset.sum_add_distrib]
        congr 1
        · simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        · exact Finset.sum_comm
    _ ≤ ∑ T' ∈ PS.powerset with T'.card ≤ R, ((-1 : ℝ) ^ T'.card *
            ((A : ℝ) / k.totient * ∏ p ∈ T', (1 / ((p : ℝ) - 1)))
              + 2 * erroClasse (2 * (A : ℝ)) (k * ∏ p ∈ T', p))
          + ∑ T' ∈ PS.powerset with T'.card = R + 1,
            ((A : ℝ) / k.totient * ∏ p ∈ T', (1 / ((p : ℝ) - 1))
              + 2 * erroClasse (2 * (A : ℝ)) (k * ∏ p ∈ T', p)) := by
        apply add_le_add
        · refine Finset.sum_le_sum fun T' hT' => ?_
          have hT'P : T' ∈ PS.powerset := (Finset.mem_filter.mp hT').1
          rw [hclass T' hT'P, mul_add]
          apply add_le_add le_rfl
          have := herr T' hT'P
          calc (-1 : ℝ) ^ T'.card * (∑ n ∈ Finset.Ioc A (2 * A),
                (if k * (∏ p ∈ T', p) ∣ n + 2 then Λ n else 0)
                - (A : ℝ) / (k * ∏ p ∈ T', p).totient)
              ≤ |(-1 : ℝ) ^ T'.card * (∑ n ∈ Finset.Ioc A (2 * A),
                (if k * (∏ p ∈ T', p) ∣ n + 2 then Λ n else 0)
                - (A : ℝ) / (k * ∏ p ∈ T', p).totient)| := le_abs_self _
            _ = |∑ n ∈ Finset.Ioc A (2 * A), (if k * (∏ p ∈ T', p) ∣ n + 2 then Λ n else 0)
                - (A : ℝ) / (k * ∏ p ∈ T', p).totient| := by
                rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            _ ≤ _ := this
        · refine Finset.sum_le_sum fun T' hT' => ?_
          have hT'P : T' ∈ PS.powerset := (Finset.mem_filter.mp hT').1
          rw [hclass T' hT'P]
          apply add_le_add le_rfl
          exact (le_abs_self _).trans (herr T' hT'P)
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have e3 : ∑ T' ∈ PS.powerset with T'.card ≤ R, (-1 : ℝ) ^ T'.card *
              ((A : ℝ) / k.totient * ∏ p ∈ T', (1 / ((p : ℝ) - 1)))
            + ∑ T' ∈ PS.powerset with T'.card = R + 1,
              (A : ℝ) / k.totient * ∏ p ∈ T', (1 / ((p : ℝ) - 1))
            = (A : ℝ) / k.totient *
              (∑ T' ∈ PS.powerset with T'.card ≤ R, (-1 : ℝ) ^ T'.card * ∏ p ∈ T', (1 / ((p : ℝ) - 1))
                + ∑ T' ∈ PS.powerset with T'.card = R + 1, ∏ p ∈ T', (1 / ((p : ℝ) - 1))) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun T' _ => ?_
          ring
        have herr0 : ∀ T', 0 ≤ 2 * erroClasse (2 * (A : ℝ)) (k * ∏ p ∈ T', p) :=
          fun T' => by have := erroClasse_nonneg (2 * (A : ℝ)) (k * ∏ p ∈ T', p); linarith
        have hsub1 : PS.powerset.filter (fun T' => T'.card ≤ R)
            ⊆ PS.powerset.filter (fun T' => T'.card ≤ R + 1) := by
          intro T' hT'
          simp only [Finset.mem_filter] at hT' ⊢
          exact ⟨hT'.1, by omega⟩
        have hsub2 : PS.powerset.filter (fun T' => T'.card = R + 1)
            ⊆ PS.powerset.filter (fun T' => T'.card ≤ R + 1) := by
          intro T' hT'
          simp only [Finset.mem_filter] at hT' ⊢
          exact ⟨hT'.1, by omega⟩
        have hdisj : Disjoint (PS.powerset.filter (fun T' => T'.card ≤ R))
            (PS.powerset.filter (fun T' => T'.card = R + 1)) := by
          rw [Finset.disjoint_filter]; intro T' _ h1 h2; omega
        have hunion := Finset.sum_union hdisj
          (f := fun T' => 2 * erroClasse (2 * (A : ℝ)) (k * ∏ p ∈ T', p))
        have hle : ∑ T' ∈ PS.powerset.filter (fun T' => T'.card ≤ R) ∪
              PS.powerset.filter (fun T' => T'.card = R + 1),
              2 * erroClasse (2 * (A : ℝ)) (k * ∏ p ∈ T', p)
            ≤ ∑ T' ∈ PS.powerset.filter (fun T' => T'.card ≤ R + 1),
              2 * erroClasse (2 * (A : ℝ)) (k * ∏ p ∈ T', p) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsub1 hsub2)
            (fun T' _ _ => herr0 T')
        have hS0 : 0 ≤ ∑ T' ∈ PS.powerset.filter (fun T' => T'.card ≤ R + 1),
              2 * erroClasse (2 * (A : ℝ)) (k * ∏ p ∈ T', p) :=
          Finset.sum_nonneg fun T' _ => herr0 T'
        linarith

/-! ## 3. A soma alternada truncada e o produto -/

theorem termo_geom {s : ℝ} (hs : 0 ≤ s) {R : ℕ} (hsR : s ≤ ((R : ℝ) + 2) / 2) (j : ℕ) :
    s ^ (R + 1 + j) / ((R + 1 + j).factorial : ℝ) ≤ (1 / 2) ^ j * (s ^ (R + 1) / (R + 1).factorial) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hf : ((R + 1 + (j + 1)).factorial : ℝ) = ((R + 1 + j) + 1) * (R + 1 + j).factorial := by
      rw [show R + 1 + (j + 1) = (R + 1 + j) + 1 by ring, Nat.factorial_succ]; push_cast; ring
    have hf0 : (0 : ℝ) < (R + 1 + j).factorial := by exact_mod_cast Nat.factorial_pos _
    have hq : s / (((R + 1 + j : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    calc s ^ (R + 1 + (j + 1)) / ((R + 1 + (j + 1)).factorial : ℝ)
        = (s ^ (R + 1 + j) / ((R + 1 + j).factorial : ℝ)) * (s / (((R + 1 + j : ℕ) : ℝ) + 1)) := by
          rw [hf, show R + 1 + (j + 1) = (R + 1 + j) + 1 by ring, pow_succ]
          push_cast
          field_simp
      _ ≤ ((1 / 2) ^ j * (s ^ (R + 1) / (R + 1).factorial)) * (1 / 2) :=
          mul_le_mul ih hq (by positivity) (by positivity)
      _ = (1 / 2) ^ (j + 1) * (s ^ (R + 1) / (R + 1).factorial) := by ring

theorem cauda_exp {s : ℝ} (hs : 0 ≤ s) {R : ℕ} (hsR : s ≤ ((R : ℝ) + 2) / 2) (n : ℕ) :
    ∑ j ∈ Finset.range n, s ^ (R + 1 + j) / ((R + 1 + j).factorial : ℝ)
      ≤ 2 * (s ^ (R + 1) / (R + 1).factorial) := by
  have hT : 0 ≤ s ^ (R + 1) / ((R + 1).factorial : ℝ) := by positivity
  have hgeo : ∀ n : ℕ, ∑ j ∈ Finset.range n, ((1 : ℝ) / 2) ^ j ≤ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : ∑ j ∈ Finset.range n, ((1 : ℝ) / 2) ^ j = 2 - 2 * (1 / 2) ^ n := by
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm (by
            have := Finset.sum_range_succ (fun j => ((1 : ℝ) / 2) ^ j) m
            have h0 : 0 ≤ ((1 : ℝ) / 2) ^ m := by positivity
            linarith)]
          ring
      rw [Finset.sum_range_succ, e]
      have h0 : 0 ≤ ((1 : ℝ) / 2) ^ n := by positivity
      linarith
  calc ∑ j ∈ Finset.range n, s ^ (R + 1 + j) / ((R + 1 + j).factorial : ℝ)
      ≤ ∑ j ∈ Finset.range n, (1 / 2) ^ j * (s ^ (R + 1) / (R + 1).factorial) :=
        Finset.sum_le_sum fun j _ => termo_geom hs hsR j
    _ = (∑ j ∈ Finset.range n, ((1 : ℝ) / 2) ^ j) * (s ^ (R + 1) / (R + 1).factorial) := by
        rw [Finset.sum_mul]
    _ ≤ 2 * (s ^ (R + 1) / (R + 1).factorial) := mul_le_mul_of_nonneg_right (hgeo n) hT

theorem alternada_le (x : ℕ → ℝ) (hx0 : ∀ p, 0 ≤ x p) (P : Finset ℕ) (R : ℕ)
    (hs : (∑ p ∈ P, x p) ≤ ((R : ℝ) + 2) / 2) :
    ∑ T ∈ P.powerset with T.card ≤ R, (-1 : ℝ) ^ T.card * ∏ p ∈ T, x p
      + ∑ T ∈ P.powerset with T.card = R + 1, ∏ p ∈ T, x p
      ≤ ∏ p ∈ P, (1 - x p) + 4 * ((∑ p ∈ P, x p) ^ (R + 1) / (R + 1).factorial) := by
  set s := ∑ p ∈ P, x p
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun p _ => hx0 p
  have hprod : ∏ p ∈ P, (1 - x p) = ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, x p := by
    have := Finset.prod_add (fun p => -x p) (fun _ => (1 : ℝ)) P
    simp only [Finset.prod_const_one, mul_one] at this
    rw [show ∏ p ∈ P, (1 - x p) = ∏ p ∈ P, (-x p + 1) by
      refine Finset.prod_congr rfl fun p _ => by ring, this]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_neg]
  have hxT : ∀ T : Finset ℕ, 0 ≤ ∏ p ∈ T, x p := fun T => Finset.prod_nonneg fun p _ => hx0 p
  -- grupos por cardinalidade
  have hgrupo : ∀ (f : ℕ → ℝ) (r : ℕ),
      ∑ T ∈ P.powerset with T.card = r, f T.card * ∏ p ∈ T, x p
        = f r * ∑ T ∈ P.powersetCard r, ∏ p ∈ T, x p := by
    intro f r
    rw [Finset.powersetCard_eq_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [(Finset.mem_filter.mp hT).2]
  have hcauda : ∑ T ∈ P.powerset with R < T.card, ∏ p ∈ T, x p ≤ 2 * (s ^ (R + 1) / (R + 1).factorial) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Ioc R P.card)
      (fun T hT => Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hT).2,
        Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)⟩)]
    have e : ∀ r ∈ Finset.Ioc R P.card, ∑ T ∈ (P.powerset.filter (fun T => R < T.card)).filter
          (fun T => T.card = r), ∏ p ∈ T, x p = ∑ T ∈ P.powersetCard r, ∏ p ∈ T, x p := by
      intro r hr
      rw [Finset.powersetCard_eq_filter, Finset.filter_filter]
      congr 1
      refine Finset.filter_congr fun T _ => ?_
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨h ▸ (Finset.mem_Ioc.mp hr).1, h⟩
    rw [Finset.sum_congr rfl e]
    calc ∑ r ∈ Finset.Ioc R P.card, ∑ T ∈ P.powersetCard r, ∏ p ∈ T, x p
        ≤ ∑ r ∈ Finset.Ioc R P.card, s ^ r / (r.factorial : ℝ) :=
          Finset.sum_le_sum fun r _ => esymm_le x hx0 P r
      _ = ∑ j ∈ Finset.range (P.card - R), s ^ (R + 1 + j) / ((R + 1 + j).factorial : ℝ) := by
          rcases le_or_gt P.card R with hle | hlt
          · rw [Finset.Ioc_eq_empty (by omega), Nat.sub_eq_zero_of_le hle]; simp
          · rw [Finset.range_eq_Ico]
            have : Finset.Ioc R P.card = (Finset.Ico 0 (P.card - R)).map (addLeftEmbedding (R + 1)) := by
              ext r
              simp only [Finset.mem_Ioc, Finset.mem_map, Finset.mem_Ico, addLeftEmbedding_apply]
              constructor
              · intro h; exact ⟨r - (R + 1), by omega, by omega⟩
              · rintro ⟨j, hj, rfl⟩; omega
            rw [this, Finset.sum_map]
            rfl
      _ ≤ 2 * (s ^ (R + 1) / (R + 1).factorial) := cauda_exp hs0 hs _
  have hR1 : ∑ T ∈ P.powerset with T.card = R + 1, ∏ p ∈ T, x p ≤ s ^ (R + 1) / (R + 1).factorial := by
    rw [← Finset.powersetCard_eq_filter]
    exact esymm_le x hx0 P (R + 1)
  have hsplit : ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, x p
      = ∑ T ∈ P.powerset with T.card ≤ R, (-1 : ℝ) ^ T.card * ∏ p ∈ T, x p
        + ∑ T ∈ P.powerset with R < T.card, (-1 : ℝ) ^ T.card * ∏ p ∈ T, x p := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases h : T.card ≤ R
    · rw [ite_eq_left h, ite_eq_right (by omega)]; ring
    · rw [ite_eq_right h, ite_eq_left (by omega)]; ring
  have htail : -(∑ T ∈ P.powerset with R < T.card, (-1 : ℝ) ^ T.card * ∏ p ∈ T, x p)
      ≤ ∑ T ∈ P.powerset with R < T.card, ∏ p ∈ T, x p := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun T _ => ?_
    have := hxT T
    rcases neg_one_pow_eq_or ℝ T.card with h | h <;> rw [h] <;> linarith
  have hs1 : 0 ≤ s ^ (R + 1) / ((R + 1).factorial : ℝ) := by positivity
  linarith [hprod, hsplit, htail, hcauda, hR1]

/-! ## 4. Mertens nos intervalos -/

theorem Pint_eq_sdiff (α x : ℝ) (j : ℕ) :
    Pint α x j = Nat.primesLE ⌊Real.exp (2 * lam α x j)⌋₊ \ Nat.primesLE ⌊Real.exp (lam α x j)⌋₊ := by
  ext p
  rw [mem_Pint, Finset.mem_sdiff, Nat.primesLE_eq_filter_range, Nat.primesLE_eq_filter_range,
    Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
  constructor
  · rintro ⟨hp, h1, h2⟩
    refine ⟨⟨Nat.lt_succ_of_le (Nat.le_floor h2), hp⟩, fun h => ?_⟩
    have := Nat.le_of_lt_succ h.1
    have : (p : ℝ) ≤ Real.exp (lam α x j) := (Nat.le_floor_iff (Real.exp_pos _).le).mp this
    linarith
  · rintro ⟨⟨h1, hp⟩, h2⟩
    refine ⟨hp, ?_, (Nat.le_floor_iff (Real.exp_pos _).le).mp (Nat.le_of_lt_succ h1)⟩
    by_contra hc
    push Not at hc
    exact h2 ⟨Nat.lt_succ_of_le (Nat.le_floor hc), hp⟩

theorem soma_inv_Pint {α x : ℝ} {j : ℕ} (hlam : Real.log 2 ≤ lam α x j) :
    Real.log 2 - 30 / lam α x j ≤ ∑ p ∈ Pint α x j, (1 : ℝ) / p := by
  set l := lam α x j
  have hl0 : 0 < l := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlam
  have hsub : Nat.primesLE ⌊Real.exp l⌋₊ ⊆ Nat.primesLE ⌊Real.exp (2 * l)⌋₊ := by
    rw [Nat.primesLE_eq_filter_range, Nat.primesLE_eq_filter_range]
    apply Finset.filter_subset_filter
    intro p hp
    rw [Finset.mem_range] at hp ⊢
    have : ⌊Real.exp l⌋₊ ≤ ⌊Real.exp (2 * l)⌋₊ :=
      Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
    omega
  rw [Pint_eq_sdiff, Finset.sum_sdiff_eq_sub hsub]
  have h2 : (2 : ℝ) ≤ Real.exp l := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp l := Real.exp_le_exp.mpr hlam
  have h2' : (2 : ℝ) ≤ Real.exp (2 * l) := h2.trans (Real.exp_le_exp.mpr (by linarith))
  have m1 := abs_le.mp (NumberTheory.TuranKubilius.abs_sum_primesLE_inv_sub_log_log_sub_meisselMertensConstant_le h2')
  have m2 := abs_le.mp (NumberTheory.TuranKubilius.abs_sum_primesLE_inv_sub_log_log_sub_meisselMertensConstant_le h2)
  rw [Real.log_exp] at m1 m2
  have e1 : Real.log (2 * l) = Real.log 2 + Real.log l := Real.log_mul (by norm_num) hl0.ne'
  rw [e1] at m1
  have e2 : 15 / (2 * l) ≤ 15 / l := by
    apply div_le_div_of_nonneg_left (by norm_num) hl0; linarith
  have e3 : 15 / l + 15 / l = 30 / l := by ring
  linarith [m1.1, m2.2]

/-! ## 5. O produto sobre os primos médios -/

theorem prod_PS_le {α x : ℝ} (hx : 1 ≤ x) (S : Finset ℕ) (hS1 : ∀ j ∈ S, 1 ≤ j)
    (hlam : ∀ j ∈ S, Real.log 2 ≤ lam α x j) :
    ∏ p ∈ S.biUnion (Pint α x), (1 - 1 / ((p : ℝ) - 1))
      ≤ Real.exp (-(∑ j ∈ S, (Real.log 2 - 30 / lam α x j))) := by
  have hdisj : (S : Set ℕ).PairwiseDisjoint (Pint α x) := by
    intro i hi j hj hij
    exact Pint_disjoint hx (hS1 i hi) (hS1 j hj) hij
  rw [Finset.prod_biUnion hdisj, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by
      have h1 := (mem_Pint.mp hp).2.1
      have h2 : (2 : ℝ) ≤ Real.exp (lam α x j) := by
        calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp (lam α x j) := Real.exp_le_exp.mpr (hlam j hj)
      have : (2 : ℝ) < p := by linarith
      have : 2 < p := by exact_mod_cast this
      exact_mod_cast this
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  · intro j hj
    have hsum := soma_inv_Pint (hlam j hj)
    calc ∏ p ∈ Pint α x j, (1 - 1 / ((p : ℝ) - 1))
        ≤ ∏ p ∈ Pint α x j, Real.exp (-(1 / (p : ℝ))) := by
          apply Finset.prod_le_prod₀
          · intro p hp
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_Pint hp).two_le
            rw [sub_nonneg, div_le_one (by linarith)]; linarith
          · intro p hp
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_Pint hp).two_le
            have h1 : 1 - 1 / ((p : ℝ) - 1) ≤ 1 - 1 / (p : ℝ) := by
              have : 1 / (p : ℝ) ≤ 1 / ((p : ℝ) - 1) :=
                one_div_le_one_div_of_le (by linarith) (by linarith)
              linarith
            have h2 : 1 - 1 / (p : ℝ) ≤ Real.exp (-(1 / (p : ℝ))) := by
              have := Real.add_one_le_exp (-(1 / (p : ℝ))); linarith
            linarith
      _ = Real.exp (-(∑ p ∈ Pint α x j, (1 : ℝ) / p)) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
      _ ≤ Real.exp (-(Real.log 2 - 30 / lam α x j)) := Real.exp_le_exp.mpr (by linarith)

/-! ## 6. A redução da parte excepcional -/

noncomputable instance (k : ℕ) : DecidablePred (tipico k) := fun _ => Classical.dec _

/-- A parte excepcional: os padrões não típicos. -/
noncomputable def excep (α x : ℝ) (B k : ℕ) (N : ℕ) : ℝ :=
  ∑ H ∈ (Finset.Icc 1 B).powerset with ¬ tipico k H, padrao α x B H N

theorem excep_nonneg (α x : ℝ) (B k N : ℕ) : 0 ≤ excep α x B k N :=
  Finset.sum_nonneg fun H _ => padrao_nonneg B H N

theorem exc_reduz {α x : ℝ} {h : ℕ → ℝ} {Y Hm : ℝ} (hY : ∀ k : ℕ, Y ≤ k → h k = 0)
    (hH : ∀ k, |h k| ≤ Hm) (B k A : ℕ) :
    ∑ n ∈ Finset.Ioc A (2 * A), Λ n * |gV h (n + 2)| * excep α x B k (n + 2)
      ≤ Hm * ∑ H ∈ (Finset.Icc 1 B).powerset with ¬ tipico k H,
          ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ n ∈ Finset.Ioc A (2 * A),
            (if d ∣ n + 2 then Λ n * crivo α x (Finset.Icc 1 B \ H) (n + 2) else 0) := by
  have hHm : 0 ≤ Hm := (abs_nonneg _).trans (hH 0)
  have hterm : ∀ n ∈ Finset.Ioc A (2 * A), Λ n * |gV h (n + 2)| * excep α x B k (n + 2)
      ≤ Hm * ∑ H ∈ (Finset.Icc 1 B).powerset with ¬ tipico k H, ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊,
          (if d ∣ n + 2 then Λ n * crivo α x (Finset.Icc 1 B \ H) (n + 2) else 0) := by
    intro n _
    have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    have hg : |gV h (n + 2)| ≤ Hm * tauY Y (n + 2) := abs_gV_le hY hH (n + 2)
    have htau : tauY Y (n + 2) ≤ ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, (if d ∣ n + 2 then (1 : ℝ) else 0) :=
      tauY_le Y (n + 2)
    have hexc : excep α x B k (n + 2) ≤ ∑ H ∈ (Finset.Icc 1 B).powerset with ¬ tipico k H,
        crivo α x (Finset.Icc 1 B \ H) (n + 2) := by
      unfold excep crivo
      exact Finset.sum_le_sum fun H _ => padrao_le_crivo B H (n + 2)
    have hc0 : ∀ H, 0 ≤ crivo α x (Finset.Icc 1 B \ H) (n + 2) := fun H => crivo_nonneg _ _
    calc Λ n * |gV h (n + 2)| * excep α x B k (n + 2)
        ≤ Λ n * (Hm * ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, (if d ∣ n + 2 then (1 : ℝ) else 0)) *
            ∑ H ∈ (Finset.Icc 1 B).powerset with ¬ tipico k H,
              crivo α x (Finset.Icc 1 B \ H) (n + 2) := by
          apply mul_le_mul _ hexc (excep_nonneg _ _ _ _ _) (by positivity)
          exact mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left htau hHm)) hΛ
      _ = Hm * ((∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, (if d ∣ n + 2 then (1 : ℝ) else 0)) *
            ∑ H ∈ (Finset.Icc 1 B).powerset with ¬ tipico k H,
              Λ n * crivo α x (Finset.Icc 1 B \ H) (n + 2)) := by
          rw [← Finset.mul_sum]
          ring
      _ = Hm * ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ H ∈ (Finset.Icc 1 B).powerset with ¬ tipico k H,
            ((if d ∣ n + 2 then (1 : ℝ) else 0) * (Λ n * crivo α x (Finset.Icc 1 B \ H) (n + 2))) := by
          rw [Finset.sum_mul_sum]
      _ = Hm * ∑ H ∈ (Finset.Icc 1 B).powerset with ¬ tipico k H, ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊,
            (if d ∣ n + 2 then Λ n * crivo α x (Finset.Icc 1 B \ H) (n + 2) else 0) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun d _ => ?_
          split_ifs <;> ring
  calc _ ≤ ∑ n ∈ Finset.Ioc A (2 * A), Hm * ∑ H ∈ (Finset.Icc 1 B).powerset with ¬ tipico k H,
        ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊,
          (if d ∣ n + 2 then Λ n * crivo α x (Finset.Icc 1 B \ H) (n + 2) else 0) :=
        Finset.sum_le_sum hterm
    _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun H _ => ?_
        rw [Finset.sum_comm]

/-- Para `d` par, só potências de 2 contam. -/
theorem exc_par {α x : ℝ} (S : Finset ℕ) {A d : ℕ} (hA : 1 ≤ A) (hd : Even d) :
    ∑ n ∈ Finset.Ioc A (2 * A), (if d ∣ n + 2 then Λ n * crivo α x S (n + 2) else 0)
      ≤ Real.log (2 * A) := by
  have h1 : ∀ n ∈ Finset.Ioc A (2 * A),
      (if d ∣ n + 2 then Λ n * crivo α x S (n + 2) else 0) ≤ (if Even n then Λ n else 0) := by
    intro n _
    by_cases hdn : d ∣ n + 2
    · rw [ite_eq_left hdn]
      have hev : Even n := by
        have : Even (n + 2) := (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hd).trans hdn))
        exact (Nat.even_add.mp this).mpr (by decide)
      rw [ite_eq_left hev]
      have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
      calc Λ n * crivo α x S (n + 2) ≤ Λ n * 1 :=
            mul_le_mul_of_nonneg_left (crivo_le_one S _) hΛ
        _ = Λ n := mul_one _
    · rw [ite_eq_right hdn]
      split_ifs
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
  calc _ ≤ ∑ n ∈ Finset.Ioc A (2 * A), (if Even n then Λ n else 0) := Finset.sum_le_sum h1
    _ ≤ ∑ n ∈ Finset.Icc 1 (2 * A), (if Even n then Λ n else 0) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          have := Finset.mem_Ioc.mp hn
          exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
        · intro n _ _; split_ifs
          · exact ArithmeticFunction.vonMangoldt_nonneg
          · exact le_rfl
    _ ≤ Real.log ((2 * A : ℕ) : ℝ) := soma_Lambda_pares (2 * A) (by omega)
    _ = Real.log (2 * A) := by push_cast; rfl

end CotaDoVazamento

#print axioms CotaDoVazamento.psi_bloco
#print axioms CotaDoVazamento.crivo_superior
#print axioms CotaDoVazamento.alternada_le
#print axioms CotaDoVazamento.soma_inv_Pint
#print axioms CotaDoVazamento.prod_PS_le
#print axioms CotaDoVazamento.exc_reduz
#print axioms CotaDoVazamento.exc_par
