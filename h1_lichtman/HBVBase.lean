/-
# BV para μ, parte 1: a torção pela coprimalidade, os números lisos e Rankin   (15/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 15/12/2026: "BVMoebius é teorema de Murty–Vatwani (Prop. 3), mas não está formalizado
  aqui. faça". Primeiro passo: as ferramentas para a soma de μ(n)χ(n) nos n coprimos com s.

DEFINIÇÕES
  cop s n  = 1 se mdc(n, s) = 1, e 0 caso contrário;   fT s χ n = cop s n · χ(n).
  Ts s χ y = Σ_{1 ≤ n ≤ y} μ(n)·cop(s, n)·χ(n).
  smInd s  = indicador dos n ≥ 1 cujos primos dividem s ("n é s-liso").
  copInd s = indicador dos n ≥ 1 coprimos com s.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `cop_eq_sum`, `sum_fT_eq` : cop(s, k) = Σ_{e | s, e | k} μ(e), e daí, para s ≠ 0,
      Σ_{k ≤ K, (k,s)=1} χ(k) = Σ_{e | s} μ(e)·χ(e)·Σ_{j ≤ K/e} χ(j).
  * `norm_sum_fT_le` : χ primitivo módulo d ≥ 2, s ≠ 0 ⟹
      ‖Σ_{k ≤ K, (k,s)=1} χ(k)‖ ≤ τ(s)·√d·(1 + log d).
  * `smInd_mul_moebius` : para s ≠ 0, (indicador s-liso) * μ = μ·(indicador coprimo com s).
  * `Ts_desdobra`, `norm_Ts_le_desdobra` : para s ≠ 0,
      Ts s χ N = Σ_{a ≤ N, a s-liso} χ(a)·Σ_{m ≤ N/a} μ(m)χ(m).
  * `card_lisos_le` (Rankin) : #{a ≤ N : a s-liso} ≤ √N·4^{ω(s)}.
  * `four_pow_le_card_divisors_sq` : para s ≠ 0, 4^{ω(s)} ≤ τ(s)².

HIPÓTESES (não provadas aqui)
  * nenhuma.

DE ONDE VÊM AS HIPÓTESES
  * Pólya–Vinogradov para caracteres primitivos é
    `DirichletCharacter.IsPrimitive.norm_sum_Ioc_le_polyaVinogradov` e a troca de somas é
    `ArithmeticFunction.sum_Icc_mul_dirichletCharacter_eq`, ambos da PaperLib
    (google-deepmind/formal-papers, commit 73c76b4, compilada aqui); `pv_Icc` copia um trecho de
    prova da PaperLib (Sieve/TypeIIPerron, Apache-2.0). O produto de Euler sobre números lisos é
    `EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum` (Mathlib).
-/
import PaperLib.NumberTheory.Sieve.TypeIIPerron
import PaperLib.NumberTheory.MoebiusAsymptotics.SiegelWalfisz
import PaperLib.NumberTheory.MoebiusAsymptotics.ExpSum
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Tactic

open Finset DirichletCharacter ArithmeticFunction

namespace BVMu

/-! ## 1. A torção pela coprimalidade com `s` -/

/-- `cop s n = 1` se `n` é coprimo com `s`, e `0` caso contrário. -/
noncomputable def cop (s n : ℕ) : ℂ := if Nat.Coprime n s then 1 else 0

lemma cop_mul (s m n : ℕ) : cop s (m * n) = cop s m * cop s n := by
  unfold cop
  by_cases hm : Nat.Coprime m s <;> by_cases hn : Nat.Coprime n s
  · rw [ite_eq_left (Nat.coprime_mul_iff_left.mpr ⟨hm, hn⟩), ite_eq_left hm, ite_eq_left hn,
      one_mul]
  · rw [ite_eq_right (fun h => hn (Nat.coprime_mul_iff_left.mp h).2), ite_eq_right hn, mul_zero]
  · rw [ite_eq_right (fun h => hm (Nat.coprime_mul_iff_left.mp h).1), ite_eq_right hm, zero_mul]
  · rw [ite_eq_right (fun h => hm (Nat.coprime_mul_iff_left.mp h).1), ite_eq_right hm, zero_mul]

lemma norm_cop_le (s n : ℕ) : ‖cop s n‖ ≤ 1 := by
  unfold cop; split_ifs <;> simp

/-- `fT s χ n = cop s n · χ(n)`. -/
noncomputable def fT (s : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) (n : ℕ) : ℂ :=
  cop s n * χ (n : ZMod d)

lemma fT_mul (s : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) (m n : ℕ) :
    fT s χ (m * n) = fT s χ m * fT s χ n := by
  unfold fT; rw [cop_mul, Nat.cast_mul, map_mul]; ring

lemma norm_fT_le (s : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) (n : ℕ) : ‖fT s χ n‖ ≤ 1 := by
  unfold fT; rw [norm_mul]
  exact (mul_le_mul (norm_cop_le s n) (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul 1)

/-- `Ts s χ y = Σ_{n ≤ y} μ(n)·cop(s,n)·χ(n)`. -/
noncomputable def Ts (s : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) (y : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊y⌋₊, (moebius n : ℂ) * fT s χ n

lemma norm_moebius_le (n : ℕ) : ‖(moebius n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  have h := ArithmeticFunction.abs_moebius_le_one (n := n)
  exact_mod_cast h

lemma norm_Ts_le (s : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) (y : ℝ) :
    ‖Ts s χ y‖ ≤ ⌊y⌋₊ := by
  unfold Ts
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Icc 1 ⌊y⌋₊, ‖(moebius n : ℂ) * fT s χ n‖ ≤ ∑ _n ∈ Icc 1 ⌊y⌋₊, (1 : ℝ) :=
        Finset.sum_le_sum fun n _ => by
          rw [norm_mul]
          exact (mul_le_mul (norm_moebius_le n) (norm_fT_le s χ n) (norm_nonneg _)
            zero_le_one).trans_eq (one_mul 1)
    _ = ⌊y⌋₊ := by simp

/-! ## 2. A coprimalidade pela fórmula de Möbius -/

lemma sum_moebius_divisors_eq (n : ℕ) :
    ∑ e ∈ n.divisors, (moebius e : ℂ) = if n = 1 then 1 else 0 := by
  have h := congr_arg (fun f : ArithmeticFunction ℂ => f n) (coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun e _ => by simp

lemma cop_eq_sum {s : ℕ} (hs : s ≠ 0) (k : ℕ) :
    cop s k = ∑ e ∈ s.divisors.filter (· ∣ k), (moebius e : ℂ) := by
  have hg : Nat.gcd k s ≠ 0 := (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hs)).ne'
  have hdiv : s.divisors.filter (· ∣ k) = (Nat.gcd k s).divisors := by
    ext e
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hes, -⟩, hek⟩; exact ⟨⟨hek, hes⟩, hg⟩
    · rintro ⟨⟨hek, hes⟩, -⟩; exact ⟨⟨hes, hs⟩, hek⟩
  rw [hdiv, sum_moebius_divisors_eq]
  unfold cop
  simp [Nat.Coprime]

lemma sum_Icc_filter_dvd {M : Type*} [AddCommMonoid M] {e : ℕ} (he : 0 < e) (K : ℕ)
    (g : ℕ → M) :
    ∑ k ∈ (Icc 1 K).filter (e ∣ ·), g k = ∑ j ∈ Icc 1 (K / e), g (e * j) := by
  symm
  refine Finset.sum_nbij' (fun j => e * j) (fun k => k / e) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_Icc] at hj
    rw [mem_filter, mem_Icc]
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero he.ne' (by omega)), ?_⟩,
      Dvd.intro j rfl⟩
    have := (Nat.le_div_iff_mul_le he).mp hj.2
    linarith [mul_comm e j]
  · intro k hk
    rw [mem_filter, mem_Icc] at hk
    rw [mem_Icc]
    obtain ⟨⟨hk1, hkK⟩, m, rfl⟩ := hk
    rw [Nat.mul_div_cancel_left m he]
    refine ⟨Nat.one_le_iff_ne_zero.mpr fun h => by simp [h] at hk1, ?_⟩
    exact (Nat.le_div_iff_mul_le he).mpr (by linarith [mul_comm e m])
  · intro j _; exact Nat.mul_div_cancel_left j he
  · intro k hk
    rw [mem_filter] at hk
    exact Nat.mul_div_cancel' hk.2
  · intro j _; rfl

lemma sum_fT_eq {s : ℕ} (hs : s ≠ 0) {d : ℕ} (χ : DirichletCharacter ℂ d) (K : ℕ) :
    ∑ k ∈ Icc 1 K, fT s χ k =
      ∑ e ∈ s.divisors, (moebius e : ℂ) * χ (e : ZMod d) *
        ∑ j ∈ Icc 1 (K / e), χ (j : ZMod d) := by
  have h1 : ∀ k, fT s χ k = ∑ e ∈ s.divisors, if e ∣ k then (moebius e : ℂ) * χ (k : ZMod d)
      else 0 := fun k => by
    unfold fT; rw [cop_eq_sum hs, Finset.sum_mul, Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  have he0 : 0 < e := Nat.pos_of_mem_divisors he
  rw [← Finset.sum_filter, ← Finset.mul_sum, sum_Icc_filter_dvd he0 K, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_mul, map_mul]; ring

/-- Pólya–Vinogradov para somas `Σ_{m ≤ K} χ(m)` (χ primitivo módulo `d ≥ 2`). -/
lemma pv_Icc {d : ℕ} (hd : 2 ≤ d) {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) (K : ℕ) :
    ‖∑ m ∈ Icc 1 K, χ (m : ZMod d)‖ ≤ Real.sqrt d * (1 + Real.log d) := by
  have hbij : (∑ m ∈ Icc 1 K, χ (m : ZMod d)) = ∑ n ∈ Finset.Ioc (0 : ℤ) (K : ℤ), χ n :=
    Finset.sum_nbij (fun m : ℕ ↦ (m : ℤ))
      (fun m hm ↦ Finset.mem_Ioc.mpr ⟨by have := (mem_Icc.mp hm).1; omega,
        by have := (mem_Icc.mp hm).2; omega⟩)
      (fun _ _ _ _ h ↦ Int.ofNat.inj h)
      (fun n hn ↦ ⟨n.toNat, mem_coe.mpr (mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega,
        by have := (Finset.mem_Ioc.mp hn).2; omega⟩), by
        dsimp; have := (Finset.mem_Ioc.mp hn).1; omega⟩)
      fun _ _ ↦ by simp
  rw [hbij]
  exact hχ.norm_sum_Ioc_le_polyaVinogradov hd 0 K

/-- **Pólya–Vinogradov com a torção**: `‖Σ_{k ≤ K, (k,s)=1} χ(k)‖ ≤ τ(s)·√d·(1 + log d)`. -/
lemma norm_sum_fT_le {s : ℕ} (hs : s ≠ 0) {d : ℕ} (hd : 2 ≤ d) {χ : DirichletCharacter ℂ d}
    (hχ : χ.IsPrimitive) (K : ℕ) :
    ‖∑ k ∈ Icc 1 K, fT s χ k‖ ≤ (s.divisors.card : ℝ) * (Real.sqrt d * (1 + Real.log d)) := by
  rw [sum_fT_eq hs χ K]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ e ∈ s.divisors, ‖(moebius e : ℂ) * χ (e : ZMod d) * ∑ j ∈ Icc 1 (K / e), χ (j : ZMod d)‖
      ≤ ∑ _e ∈ s.divisors, Real.sqrt d * (1 + Real.log d) := Finset.sum_le_sum fun e _ => by
        rw [norm_mul, norm_mul]
        have h1 : ‖(moebius e : ℂ)‖ * ‖χ (e : ZMod d)‖ ≤ 1 :=
          (mul_le_mul (norm_moebius_le e) (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul 1)
        exact (mul_le_mul h1 (pv_Icc hd hχ (K / e)) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _)
    _ = (s.divisors.card : ℝ) * (Real.sqrt d * (1 + Real.log d)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-! ## 3. O desdobramento pelos números `s`-lisos -/

/-- Indicador dos `n ≥ 1` cujos primos dividem `s`. -/
noncomputable def smInd (s : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n ≠ 0 ∧ n.primeFactors ⊆ s.primeFactors then 1 else 0
  map_zero' := by simp

/-- Indicador dos `n ≥ 1` coprimos com `s`. -/
noncomputable def copInd (s : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n ≠ 0 ∧ Nat.Coprime n s then 1 else 0
  map_zero' := by simp

lemma smInd_apply (s n : ℕ) :
    smInd s n = if n ≠ 0 ∧ n.primeFactors ⊆ s.primeFactors then 1 else 0 := rfl

lemma copInd_apply (s n : ℕ) : copInd s n = if n ≠ 0 ∧ Nat.Coprime n s then 1 else 0 := rfl

lemma isMultiplicative_smInd (s : ℕ) : (smInd s).IsMultiplicative := by
  refine ⟨by simp [smInd_apply], fun {m n} _ => ?_⟩
  simp only [smInd_apply]
  by_cases hm : m = 0
  · subst hm; simp
  by_cases hn : n = 0
  · subst hn; simp
  simp only [Nat.primeFactors_mul hm hn, Finset.union_subset_iff, ne_eq, mul_eq_zero, hm, hn,
    or_self, not_false_eq_true, true_and]
  split_ifs <;> simp_all

lemma isMultiplicative_copInd (s : ℕ) : (copInd s).IsMultiplicative := by
  refine ⟨by simp [copInd_apply], fun {m n} _ => ?_⟩
  simp only [copInd_apply]
  by_cases hm : m = 0
  · subst hm; simp
  by_cases hn : n = 0
  · subst hn; simp
  simp only [ne_eq, mul_eq_zero, hm, hn, or_self, not_false_eq_true, true_and,
    Nat.coprime_mul_iff_left]
  split_ifs <;> simp_all

lemma smInd_mul_moebius {s : ℕ} (hs : s ≠ 0) :
    smInd s * (moebius : ArithmeticFunction ℝ) =
      (moebius : ArithmeticFunction ℝ).pmul (copInd s) := by
  have hm1 : (smInd s * (moebius : ArithmeticFunction ℝ)).IsMultiplicative :=
    (isMultiplicative_smInd s).mul isMultiplicative_moebius.intCast
  have hm2 : ((moebius : ArithmeticFunction ℝ).pmul (copInd s)).IsMultiplicative :=
    isMultiplicative_moebius.intCast.pmul (isMultiplicative_copInd s)
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _ hm1 _ hm2).mpr fun p i hp => ?_
  rw [pmul_apply, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => smInd s a * (moebius : ArithmeticFunction ℝ) b)]
  simp only [intCoe_apply]
  have hpi : p ^ i ≠ 0 := pow_ne_zero _ hp.ne_zero
  by_cases hps : p ∣ s
  · -- todos os divisores de `p^i` são lisos
    have hsm : ∀ a ∈ (p ^ i).divisors, smInd s a = 1 := fun a ha => by
      rw [smInd_apply, ite_eq_left]
      refine ⟨Nat.ne_of_gt (Nat.pos_of_mem_divisors ha), fun q hq => ?_⟩
      have hqa := Nat.mem_primeFactors.mp hq
      have hqp : q ∣ p ^ i := hqa.2.1.trans (Nat.dvd_of_mem_divisors ha)
      have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hqa.1 hp).mp (hqa.1.dvd_of_dvd_pow hqp)
      rw [hq_eq]
      exact Nat.mem_primeFactors.mpr ⟨hp, hps, hs⟩
    rw [Finset.sum_congr rfl fun a ha => by rw [hsm a ha, one_mul]]
    rw [Nat.sum_div_divisors (p ^ i) (fun b => (moebius b : ℝ))]
    have h0 := sum_moebius_divisors_eq (p ^ i)
    have hR : ∑ e ∈ (p ^ i).divisors, (moebius e : ℝ) = if p ^ i = 1 then 1 else 0 := by
      have := congr_arg Complex.re h0
      simp only [Complex.re_sum, Complex.intCast_re] at this
      rw [this]; split_ifs <;> simp
    rw [hR, copInd_apply]
    by_cases hi : i = 0
    · subst hi; simp
    · have hpi1 : p ^ i ≠ 1 := fun h => hi (by
        rcases (Nat.pow_eq_one).mp h with h | h
        · exact absurd h hp.ne_one
        · exact h)
      have hnc : ¬ Nat.Coprime (p ^ i) s := fun h =>
        hp.ne_one (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left (dvd_pow_self p hi) h)
          hps)
      simp [hpi1, hnc, hp.ne_one, hi]
  · -- só o divisor 1 é liso
    have hsm : ∀ a ∈ (p ^ i).divisors, smInd s a = if a = 1 then 1 else 0 := fun a ha => by
      rw [smInd_apply]
      by_cases ha1 : a = 1
      · subst ha1; simp
      · rw [ite_eq_right ha1, ite_eq_right]
        rintro ⟨-, hsub⟩
        obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors ha)
        have hj0 : j ≠ 0 := by rintro rfl; exact ha1 (pow_zero p)
        have hpm : p ∈ (p ^ j).primeFactors := Nat.mem_primeFactors.mpr
          ⟨hp, dvd_pow_self p hj0, pow_ne_zero _ hp.ne_zero⟩
        exact hps (Nat.dvd_of_mem_primeFactors (hsub hpm))
    rw [Finset.sum_congr rfl fun a ha => by rw [hsm a ha]]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' (p ^ i).divisors 1, ite_eq_left (Nat.one_mem_divisors.mpr hpi),
      Nat.div_one, copInd_apply, ite_eq_left ⟨hpi, Nat.Coprime.pow_left i
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr hps)⟩, mul_one]

/-- **Desdobramento**: `Ts s χ N = Σ_{a ≤ N, a s-liso} χ(a) · Σ_{m ≤ N/a} μ(m) χ(m)`. -/
lemma Ts_desdobra {s : ℕ} (hs : s ≠ 0) {d : ℕ} (χ : DirichletCharacter ℂ d) (N : ℕ) :
    Ts s χ N = ∑ a ∈ (Icc 1 N).filter (fun a => a.primeFactors ⊆ s.primeFactors),
      χ (a : ZMod d) * moebiusTwistSum d χ ((N / a : ℕ) : ℝ) := by
  have h1 : Ts s χ N = ∑ n ∈ Icc 1 N,
      (((smInd s * (moebius : ArithmeticFunction ℝ)) n : ℝ) : ℂ) * χ (n : ZMod d) := by
    unfold Ts
    rw [Nat.floor_natCast]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    rw [smInd_mul_moebius hs, pmul_apply, copInd_apply, intCoe_apply]
    unfold fT cop
    by_cases hc : Nat.Coprime n s
    · rw [ite_eq_left hc, ite_eq_left ⟨hn0, hc⟩]; push_cast; ring
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2)]; push_cast; ring
  rw [h1, sum_Icc_mul_dirichletCharacter_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha0 : a ≠ 0 := by have := (mem_Icc.mp ha).1; omega
  rw [moebiusTwistSum_natCast, smInd_apply]
  by_cases hsm : a.primeFactors ⊆ s.primeFactors
  · rw [ite_eq_left ⟨ha0, hsm⟩, ite_eq_left hsm, Complex.ofReal_one, one_mul]
    congr 1
  · rw [ite_eq_right (fun h => hsm h.2), ite_eq_right hsm, Complex.ofReal_zero, zero_mul, zero_mul]

/-- Cota pelo desdobramento. -/
lemma norm_Ts_le_desdobra {s : ℕ} (hs : s ≠ 0) {d : ℕ} (χ : DirichletCharacter ℂ d) (N : ℕ) :
    ‖Ts s χ N‖ ≤ ∑ a ∈ (Icc 1 N).filter (fun a => a.primeFactors ⊆ s.primeFactors),
      ‖moebiusTwistSum d χ ((N / a : ℕ) : ℝ)‖ := by
  rw [Ts_desdobra hs]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

/-! ## 4. Rankin: poucos números `s`-lisos -/

lemma two_pow_card_primeFactors_le {s : ℕ} (hs : s ≠ 0) :
    2 ^ s.primeFactors.card ≤ s.divisors.card := by
  rw [Nat.card_divisors hs]
  calc 2 ^ s.primeFactors.card = ∏ _p ∈ s.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ s.primeFactors, (s.factorization p + 1) := Finset.prod_le_prod fun p hp => by
        have : s.factorization p ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
        omega

lemma geom_le_four {p : ℕ} (hp : p.Prime) :
    (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 4 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
    have hs : (4 / 3 : ℝ) ≤ Real.sqrt p := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- **Rankin**: `#{a ≤ N : a s-liso} ≤ √N · 4^{ω(s)}`. -/
lemma card_lisos_le (s N : ℕ) :
    (((Icc 1 N).filter (fun a => a.primeFactors ⊆ s.primeFactors)).card : ℝ) ≤
      Real.sqrt N * 4 ^ s.primeFactors.card := by
  classical
  set F := (Icc 1 N).filter (fun a => a.primeFactors ⊆ s.primeFactors) with hF
  let f : ℕ → ℝ := fun n => (n : ℝ) ^ (-(1 / 2 : ℝ))
  have hf1 : f 1 = 1 := by simp [f]
  have hfmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := fun {m n} _ => by
    simp only [f, Nat.cast_mul]
    exact Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)
  have hfpow : ∀ (p n : ℕ), f (p ^ n) = ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ n := fun p n => by
    simp only [f, Nat.cast_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
      ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]
  have hr_lt : ∀ {p : ℕ}, p.Prime → (p : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := fun {p} hp => by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ ↦ ‖f (p ^ n)‖) := fun {p} hp => by
    simp_rw [hfpow, Real.norm_eq_abs, abs_pow, abs_of_nonneg (Real.rpow_nonneg
      (Nat.cast_nonneg p) _)]
    exact summable_geometric_of_lt_one (Real.rpow_nonneg (Nat.cast_nonneg p) _) (hr_lt hp)
  obtain ⟨-, hHas⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hf1 hfmul hsum s.primeFactors
  -- a soma sobre `F` é limitada pelo produto de Euler
  have hFsub : ∀ a ∈ F, a ∈ Nat.factoredNumbers s.primeFactors := fun a ha => by
    have ha' := mem_filter.mp ha
    have ha0 : a ≠ 0 := by have := (mem_Icc.mp ha'.1).1; omega
    exact Nat.mem_factoredNumbers_of_primeFactors_subset ha0 ha'.2
  have hle_tsum : ∑ a ∈ F, f a ≤ ∏ p ∈ s.primeFactors with p.Prime, ∑' n : ℕ, f (p ^ n) := by
    have h := sum_le_hasSum (F.subtype (· ∈ Nat.factoredNumbers s.primeFactors))
      (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hHas
    rwa [Finset.sum_subtype_of_mem (fun a => f a) hFsub] at h
  have hprod : ∏ p ∈ s.primeFactors with p.Prime, ∑' n : ℕ, f (p ^ n) ≤
      4 ^ s.primeFactors.card := by
    have hfilt : s.primeFactors.filter Nat.Prime = s.primeFactors :=
      Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp
    rw [hfilt]
    calc ∏ p ∈ s.primeFactors, ∑' n : ℕ, f (p ^ n)
        ≤ ∏ _p ∈ s.primeFactors, (4 : ℝ) := Finset.prod_le_prod₀
          (fun p _ => tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _)
          fun p hp => by
            have hpp := Nat.prime_of_mem_primeFactors hp
            simp_rw [hfpow]
            rw [tsum_geometric_of_lt_one (Real.rpow_nonneg (Nat.cast_nonneg p) _) (hr_lt hpp)]
            exact geom_le_four hpp
      _ = 4 ^ s.primeFactors.card := by simp
  -- cada termo `√N · a^{-1/2} ≥ 1`
  have hone : ∀ a ∈ F, (1 : ℝ) ≤ Real.sqrt N * f a := fun a ha => by
    have ha' := mem_Icc.mp (mem_filter.mp ha).1
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have haN : (a : ℝ) ≤ N := by exact_mod_cast ha'.2
    simp only [f]
    rw [Real.rpow_neg ha_pos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.mpr ha_pos), one_mul]
    exact Real.sqrt_le_sqrt haN
  calc (F.card : ℝ) = ∑ _a ∈ F, (1 : ℝ) := by simp
    _ ≤ ∑ a ∈ F, Real.sqrt N * f a := Finset.sum_le_sum hone
    _ = Real.sqrt N * ∑ a ∈ F, f a := by rw [Finset.mul_sum]
    _ ≤ Real.sqrt N * 4 ^ s.primeFactors.card :=
        mul_le_mul_of_nonneg_left (hle_tsum.trans hprod) (Real.sqrt_nonneg _)

lemma four_pow_le_card_divisors_sq {s : ℕ} (hs : s ≠ 0) :
    (4 : ℝ) ^ s.primeFactors.card ≤ (s.divisors.card : ℝ) ^ 2 := by
  have h := two_pow_card_primeFactors_le hs
  have h' : ((2 : ℝ) ^ s.primeFactors.card) ≤ s.divisors.card := by exact_mod_cast h
  calc (4 : ℝ) ^ s.primeFactors.card = ((2 : ℝ) ^ s.primeFactors.card) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ (s.divisors.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h' 2

end BVMu

#print axioms BVMu.norm_sum_fT_le
#print axioms BVMu.Ts_desdobra
#print axioms BVMu.card_lisos_le
#print axioms BVMu.four_pow_le_card_divisors_sq
