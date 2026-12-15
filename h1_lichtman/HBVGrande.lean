/-
# BV para μ, parte 3: condutores grandes (Vaughan para μ, torção por s)   (15/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 15/12/2026: "BVMoebius é teorema de Murty–Vatwani (Prop. 3), mas não está formalizado
  aqui. faça". Terceiro passo: a soma sobre caracteres primitivos de condutor grande.

DEFINIÇÕES
  αs s U m = b_U(m)·cop(s, m)   (b_U = peso do Tipo II de Vaughan);   βs s r = μ(r)·cop(s, r).
  blkSup s U N₀ d χ i x = sup_{y∈[2,x]} da norma do i-ésimo bloco diádico do Tipo II.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `typeII_reindex` : o Tipo II da identidade de Vaughan para μ (U = V natural) é
      Σ_{U<m≤y} Σ_{U<r≤y, mr≤y} αs(m)·βs(r)·χ(mr).
  * `norm_Ts_sub_typeII_le` (Tipo I) : χ primitivo módulo d ≥ 2, s ≠ 0, x ≥ e²⁰, 2 ≤ y ≤ x, d ≤ x,
      1 ≤ U ≤ x ⟹ ‖Ts s χ y − Tipo II‖ ≤ 10·τ(s)·U²·√d·(log x)².
  * `exists_large_conductor_Ts_sup_le` : para todo A > 0 existem X₃ ≥ e²⁰ e C > 0 tais que, para
      x ≥ X₃, Q ≤ √x/(log x)^{A+10}, s ≠ 0 com τ(s) ≤ x^{1/8},
      Σ_{2≤d≤Q, d>(log x)^{2A+20}} φ(d)⁻¹ Σ_{χ primitivo mod d} sup_{y∈[2,x]} ‖Ts s χ y‖
        ≤ C·x/(log x)^{A+2}.

HIPÓTESES (não provadas aqui)
  * nenhuma.

DE ONDE VÊM AS HIPÓTESES
  * A identidade de Vaughan para μ é `ArithmeticFunction.sum_Icc_moebius_mul_eq_vaughan` (PaperLib,
    MoebiusAsymptotics/ExpSum, google-deepmind/formal-papers, commit 73c76b4, compilada aqui).
    A prova de `exists_large_conductor_Ts_sup_le` é uma cópia adaptada de
    `Chebyshev.exists_large_conductor_psiTwist_sup_le` (PaperLib, Sieve/TypeIIPerron, Apache-2.0):
    Λ trocado por μ, a torção por s e o fator τ(s) no Tipo I, absorvido por τ(s) ≤ x^{1/8}.
-/
import HBVBase
import HBVTipoII
import PaperLib.NumberTheory.MoebiusAsymptotics.ExpSum
import Mathlib.Tactic

open Finset DirichletCharacter ArithmeticFunction LargeSieve

namespace BVMu

/-- Coeficiente do Tipo II de μ com a torção: `αs s U m = b_U(m)·cop(s, m)`. -/
noncomputable def αs (s U m : ℕ) : ℂ := (vaughanWeightB (U : ℝ) m : ℂ) * cop s m

/-- `βs s r = μ(r)·cop(s, r)`. -/
noncomputable def βs (s r : ℕ) : ℂ := (moebius r : ℂ) * cop s r

lemma norm_αs_le (s U : ℕ) (m : ℕ) : ‖αs s U m‖ ≤ |vaughanWeightB (U : ℝ) m| := by
  unfold αs; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_cop_le s m)

lemma norm_βs_le (s : ℕ) (r : ℕ) : ‖βs s r‖ ≤ 1 := by
  unfold βs; rw [norm_mul]
  exact (mul_le_mul (norm_moebius_le r) (norm_cop_le s r) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul 1)

/-- O Tipo II da identidade de Vaughan para μ (PaperLib, com U = V natural), na forma do
bloco de `HBVTipoII`. -/
lemma typeII_reindex (s : ℕ) {U : ℕ} (hU1 : 1 ≤ U) {d : ℕ} (χ : DirichletCharacter ℂ d)
    {y : ℝ} (hy : 1 ≤ y) :
    moebiusSumTypeII (U : ℝ) (U : ℝ) y (fT s χ) =
      ∑ m ∈ Ioc U ⌊y⌋₊, ∑ r ∈ (Ioc U ⌊y⌋₊).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
        αs s U m * βs s r * χ ((m * r : ℕ) : ZMod d) := by
  have hy0 : 0 ≤ y := by linarith
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU1
  rw [moebiusSumTypeII_def, Nat.floor_natCast]
  have hin : ∀ m : ℕ, 1 ≤ m →
      Ioc U ⌊y / m⌋₊ = (Ioc U ⌊y⌋₊).filter (fun r ↦ m * r ≤ ⌊y⌋₊) := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    ext r
    simp only [mem_Ioc, mem_filter]
    constructor
    · rintro ⟨hUr, hr⟩
      have h1 : (r : ℝ) ≤ y / m := (Nat.le_floor_iff (div_nonneg hy0 hm0.le)).mp hr
      have h2 : ((m * r : ℕ) : ℝ) ≤ y := by
        push_cast; rw [le_div_iff₀ hm0] at h1; linarith
      have h3 : m * r ≤ ⌊y⌋₊ := Nat.le_floor h2
      exact ⟨⟨hUr, le_trans (Nat.le_mul_of_pos_left r hm) h3⟩, h3⟩
    · rintro ⟨⟨hUr, _⟩, h3⟩
      refine ⟨hUr, Nat.le_floor ?_⟩
      have h2 : ((m * r : ℕ) : ℝ) ≤ y := (Nat.cast_le.mpr h3).trans (Nat.floor_le hy0)
      rw [le_div_iff₀ hm0]; push_cast at h2; linarith
  calc ∑ m ∈ Ioc U ⌊y / U⌋₊, (vaughanWeightB (U : ℝ) m : ℂ) *
        ∑ r ∈ Ioc U ⌊y / m⌋₊, (moebius r : ℂ) * fT s χ (m * r)
      = ∑ m ∈ Ioc U ⌊y / U⌋₊, ∑ r ∈ (Ioc U ⌊y⌋₊).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
          αs s U m * βs s r * χ ((m * r : ℕ) : ZMod d) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 : 1 ≤ m := by have := (mem_Ioc.mp hm).1; omega
        rw [hin m hm1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold αs βs fT; rw [cop_mul]; ring
    _ = ∑ m ∈ Ioc U ⌊y⌋₊, ∑ r ∈ (Ioc U ⌊y⌋₊).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
          αs s U m * βs s r * χ ((m * r : ℕ) : ZMod d) := by
        apply Finset.sum_subset
        · intro m hm
          rw [mem_Ioc] at hm ⊢
          exact ⟨hm.1, hm.2.trans (Nat.floor_mono (div_le_self hy0 (by exact_mod_cast hU1)))⟩
        · intro m hm hnot
          apply Finset.sum_eq_zero
          intro r hr
          exfalso
          rw [mem_Ioc] at hm hnot
          rw [mem_filter, mem_Ioc] at hr
          have hmU : ⌊y / U⌋₊ < m := by
            by_contra h; exact hnot ⟨hm.1, not_lt.mp h⟩
          have h1 : y / U < m := (Nat.floor_lt (div_nonneg hy0 hU0.le)).mp hmU
          have h2 : y < (m : ℝ) * U := by rwa [div_lt_iff₀ hU0] at h1
          have h3 : ((m * r : ℕ) : ℝ) ≤ y := (Nat.cast_le.mpr hr.2).trans (Nat.floor_le hy0)
          have h4 : (m : ℝ) * U ≤ ((m * r : ℕ) : ℝ) := by
            push_cast
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr.1.1.le) (Nat.cast_nonneg m)
          linarith

lemma norm_short_le (s : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) (N : ℝ) (U : ℕ) :
    ‖∑ n ∈ Icc 1 ⌊min N (U : ℝ)⌋₊, (moebius n : ℂ) * fT s χ n‖ ≤ U := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Icc 1 ⌊min N (U : ℝ)⌋₊, ‖(moebius n : ℂ) * fT s χ n‖
      ≤ ∑ _n ∈ Icc 1 ⌊min N (U : ℝ)⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
        rw [norm_mul]
        exact (mul_le_mul (norm_moebius_le n) (norm_fT_le s χ n) (norm_nonneg _)
          zero_le_one).trans_eq (one_mul 1)
    _ = ⌊min N (U : ℝ)⌋₊ := by simp
    _ ≤ U := by
        have h : ⌊min N (U : ℝ)⌋₊ ≤ U :=
          (Nat.floor_mono (min_le_right N (U : ℝ))).trans (by rw [Nat.floor_natCast])
        exact_mod_cast h

set_option maxHeartbeats 1000000 in
/-- **Tipo I de Vaughan para μ com a torção**: a diferença entre `Ts s χ y` e o Tipo II é
`≤ 10·τ(s)·U²·√d·(log x)²` (χ primitivo módulo d ≥ 2). -/
theorem norm_Ts_sub_typeII_le {s : ℕ} (hs : s ≠ 0) {d : ℕ} (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) {x y : ℝ} (hx : Real.exp 20 ≤ x)
    (hy2 : 2 ≤ y) (hyx : y ≤ x) (hdx : (d : ℝ) ≤ x) {U : ℕ} (hU1 : 1 ≤ U)
    (hUx : (U : ℝ) ≤ x) :
    ‖Ts s χ y - ∑ m ∈ Ioc U ⌊y⌋₊, ∑ r ∈ (Ioc U ⌊y⌋₊).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
        αs s U m * βs s r * χ ((m * r : ℕ) : ZMod d)‖ ≤
      10 * (s.divisors.card : ℝ) * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 := by
  have hx_pos : 0 < x := (Real.exp_pos 20).trans_le hx
  have hlogx_ge20 : 20 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hx
  have hU : (1 : ℝ) ≤ U := Nat.one_le_cast.mpr hU1
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have hvau := sum_Icc_moebius_mul_eq_vaughan hU hU hy1 (fT s χ)
  have hTs : Ts s χ y = ∑ n ∈ Icc 1 ⌊y⌋₊, (moebius n : ℂ) * fT s χ n := rfl
  rw [hTs, hvau, typeII_reindex s hU1 χ hy1, add_sub_cancel_right]
  set τs : ℝ := (s.divisors.card : ℝ) with hτs
  have hτ1 : 1 ≤ τs := by
    have : 1 ≤ s.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hs⟩
    rw [hτs]; exact_mod_cast this
  have hsqd : 1 ≤ Real.sqrt d := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)]; exact_mod_cast (by omega : 1 ≤ d)
  have hlogd : 1 + Real.log d ≤ 2 * Real.log x := by
    have := Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) hdx
    linarith
  have hlogU : 1 + Real.log (2 * ((U * U : ℕ) : ℝ)) ≤ 3 * Real.log x := by
    have hU0 : (0 : ℝ) < U := by linarith
    have h1 : Real.log (2 * ((U * U : ℕ) : ℝ)) = Real.log 2 + 2 * Real.log U := by
      push_cast
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hU0.ne' hU0.ne']; ring
    have h2 : Real.log U ≤ Real.log x := Real.log_le_log hU0 hUx
    rw [h1]; linarith [Real.log_two_lt_d9]
  have hZ : ‖moebiusSumZero (U : ℝ) y (fT s χ)‖ ≤ U := norm_short_le s χ y U
  have hT2 : ‖moebiusSumTruncTwo (U : ℝ) y (fT s χ)‖ ≤ U := norm_short_le s χ y U
  have hI : ‖moebiusSumTypeI (U : ℝ) (U : ℝ) y (fT s χ)‖ ≤
      6 * τs * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 := by
    rw [moebiusSumTypeI_def]
    have hUU : ⌊(U : ℝ) * (U : ℝ)⌋₊ = U * U := by rw [← Nat.cast_mul, Nat.floor_natCast]
    rw [hUU]
    have hpt : ∀ e ∈ Icc 1 (U * U), ‖(moebiusVaughanA (U : ℝ) (U : ℝ) e : ℂ) *
        ∑ k ∈ Icc 1 ⌊y / e⌋₊, fT s χ (e * k)‖ ≤
        (e.divisors.card : ℝ) * (τs * (Real.sqrt d * (1 + Real.log d))) := by
      intro e _
      have hfac : ∑ k ∈ Icc 1 ⌊y / e⌋₊, fT s χ (e * k) =
          fT s χ e * ∑ k ∈ Icc 1 ⌊y / e⌋₊, fT s χ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => fT_mul s χ e k
      rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := abs_moebiusVaughanA_le_card_divisors (U : ℝ) (U : ℝ) e
      have h2 := norm_sum_fT_le hs hd hχ ⌊y / e⌋₊
      have h3 := norm_fT_le s χ e
      calc |moebiusVaughanA (U : ℝ) (U : ℝ) e| *
            (‖fT s χ e‖ * ‖∑ k ∈ Icc 1 ⌊y / e⌋₊, fT s χ k‖)
          ≤ (e.divisors.card : ℝ) * (1 * (τs * (Real.sqrt d * (1 + Real.log d)))) :=
            mul_le_mul h1 (mul_le_mul h3 h2 (norm_nonneg _) zero_le_one) (by positivity)
              (Nat.cast_nonneg _)
        _ = (e.divisors.card : ℝ) * (τs * (Real.sqrt d * (1 + Real.log d))) := by ring
    have hUU1 : 1 ≤ U * U := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hdiv := Nat.sum_Icc_card_divisors_le hUU1
    calc ‖∑ e ∈ Icc 1 (U * U), (moebiusVaughanA (U : ℝ) (U : ℝ) e : ℂ) *
          ∑ k ∈ Icc 1 ⌊y / e⌋₊, fT s χ (e * k)‖
        ≤ ∑ e ∈ Icc 1 (U * U), (e.divisors.card : ℝ) * (τs * (Real.sqrt d * (1 + Real.log d))) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
      _ = (∑ e ∈ Icc 1 (U * U), (e.divisors.card : ℝ)) *
            (τs * (Real.sqrt d * (1 + Real.log d))) := by rw [Finset.sum_mul]
      _ ≤ (((U * U : ℕ) : ℝ) * (1 + Real.log (2 * ((U * U : ℕ) : ℝ)))) *
            (τs * (Real.sqrt d * (1 + Real.log d))) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ ≤ (((U * U : ℕ) : ℝ) * (3 * Real.log x)) * (τs * (Real.sqrt d * (2 * Real.log x))) := by
          gcongr
      _ = 6 * τs * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 := by push_cast; ring
  have hshort2 : (U : ℝ) + U ≤ 2 * τs * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 := by
    have hU2 : (U : ℝ) ≤ (U : ℝ) ^ 2 := by nlinarith
    have hl : (1 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith
    have h1 : (U : ℝ) ^ 2 ≤ τs * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 := by
      have h2 : 1 ≤ τs * Real.sqrt d * (Real.log x) ^ 2 := by
        have h3 : 1 ≤ τs * Real.sqrt d := one_le_mul_of_one_le_of_one_le hτ1 hsqd
        exact one_le_mul_of_one_le_of_one_le h3 hl
      calc (U : ℝ) ^ 2 = (U : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (U : ℝ) ^ 2 * (τs * Real.sqrt d * (Real.log x) ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = τs * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 := by ring
    linarith
  calc ‖moebiusSumZero (U : ℝ) y (fT s χ) + moebiusSumTruncTwo (U : ℝ) y (fT s χ) -
        moebiusSumTypeI (U : ℝ) (U : ℝ) y (fT s χ)‖
      ≤ ‖moebiusSumZero (U : ℝ) y (fT s χ)‖ + ‖moebiusSumTruncTwo (U : ℝ) y (fT s χ)‖ +
          ‖moebiusSumTypeI (U : ℝ) (U : ℝ) y (fT s χ)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (U : ℝ) + U + 6 * τs * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 :=
        add_le_add (add_le_add hZ hT2) hI
    _ ≤ 10 * τs * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 := by linarith

noncomputable def blkSup (s U N₀ d : ℕ) (χ : DirichletCharacter ℂ d)
    (i : ℕ) (x : ℝ) : ℝ :=
  sSup ((fun y ↦
    ‖∑ m ∈ Ioc (2 ^ i * U) (min (2 ^ (i + 1) * U) (N₀ / U)),
      ∑ r ∈ (Ioc U (N₀ / (2 ^ i * U))).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
        αs s U m * βs s r *
          χ ((m * r : ℕ) : ZMod d)‖) '' Set.Icc 2 x)

set_option maxHeartbeats 1000000 in
/-- Large-conductor Bombieri–Vinogradov bound for $(\log x)^{2A+20} < d \le Q \le \sqrt{x} /
(\log x)^{A+10}$: for every $A > 0$, there exist $X_3 \ge e^{20}$ and $C_{\mathrm{lg}} > 0$
bounding $\sum_{(\log x)^{2A+20} < d \le Q} \varphi(d)^{-1} \sum_{\chi \bmod d}^*
\sup_{2 \le y \le x} \|\psi(y, \chi)\| \le C_{\mathrm{lg}} x / (\log x)^{A + 2}$. -/
theorem exists_large_conductor_Ts_sup_le (A : ℝ) (hA : 0 < A) :
    ∃ X₃ C_lg : ℝ, Real.exp 20 ≤ X₃ ∧ 0 < C_lg ∧ ∀ x Q : ℝ, X₃ ≤ x →
      Q ≤ Real.sqrt x / (Real.log x) ^ (A + 10) →
      ∀ s : ℕ, s ≠ 0 → (s.divisors.card : ℝ) ≤ x ^ (1 / 8 : ℝ) →
      (∑ d ∈ (Finset.Icc (2 : ℕ) ⌊Q⌋₊).filter
          (fun d : ℕ ↦ (Real.log x) ^ (2 * A + 20) < (d : ℝ)),
        (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            sSup ((fun y ↦ ‖Ts s χ y‖) '' Set.Icc 2 x)) ≤
        C_lg * x / (Real.log x) ^ (A + 2) := by
  obtain ⟨X_ti, hX_ti, hlog_ti⟩ :=
    Real.exists_threshold_rpow_log_le (9 * A + 85) (1 / 8) (by norm_num)
  refine ⟨X_ti, 20000, hX_ti, by norm_num, fun x Q hx hQ s hs hτ ↦ ?_⟩
  have hx20 : Real.exp 20 ≤ x := hX_ti.trans hx
  have hx_pos : 0 < x := (Real.exp_pos 20).trans_le hx20
  have hx2 : 2 ≤ x := two_le_exp_twenty.trans hx20
  have hlogx_ge20 : 20 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hx20
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogB_ge1 : 1 ≤ (Real.log x) ^ (A + 10) := Real.one_le_rpow (by linarith) (by positivity)
  have hQ_sqrt : Q ≤ Real.sqrt x := hQ.trans (div_le_self (Real.sqrt_nonneg x) hlogB_ge1)
  let P₀_r : ℝ := (Real.log x) ^ (2 * A + 20)
  let P₀ : ℕ := ⌊P₀_r⌋₊
  let U : ℕ := ⌊(Real.log x) ^ (4 * A + 40)⌋₊
  have hP₀_r_ge2 : 2 ≤ P₀_r := calc (2 : ℝ) ≤ 20 ^ (2 : ℝ) := by norm_num
    _ ≤ (Real.log x) ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hlogx_ge20 (by norm_num)
    _ ≤ P₀_r := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hP₀_1 : 1 ≤ P₀ := Nat.le_floor (by norm_num; linarith)
  have hP₀_ge_half : P₀_r / 2 ≤ (P₀ : ℝ) := by
    have hfl : P₀_r < (P₀ : ℝ) + 1 := Nat.lt_floor_add_one P₀_r
    linarith [hP₀_r_ge2]
  have hU_ge2 : 2 ≤ U := Nat.le_floor (calc (2 : ℝ) ≤ 20 ^ (2 : ℝ) := by norm_num
    _ ≤ (Real.log x) ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hlogx_ge20 (by norm_num)
    _ ≤ (Real.log x) ^ (4 * A + 40) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hU1 : 1 ≤ U := by omega
  have hU_le_r : (U : ℝ) ≤ (Real.log x) ^ (4 * A + 40) := Nat.floor_le (by positivity)
  set τs : ℝ := (s.divisors.card : ℝ) with hτs_def
  have hτs_nn : 0 ≤ τs := Nat.cast_nonneg _
  have hUx : (U : ℝ) ≤ x := by
    have h1 : (Real.log x) ^ (4 * A + 40) ≤ (Real.log x) ^ (9 * A + 85) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : x ^ (1 / 8 : ℝ) ≤ x := by
      calc x ^ (1 / 8 : ℝ) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = x := Real.rpow_one x
    exact hU_le_r.trans (h1.trans ((hlog_ti x hx).trans h2))
  let S_big : Finset ℕ := (Finset.Icc (2 : ℕ) ⌊Q⌋₊).filter (fun d : ℕ ↦ P₀_r < (d : ℝ))
  rcases Nat.eq_zero_or_pos ⌊Q⌋₊ with hQ0 | hQ_pos
  · have hemp : S_big = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro d hd
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      omega
    dsimp [S_big] at hemp
    rw [hemp, Finset.sum_empty]; positivity
  have hQ_nn : 0 ≤ Q := by
    by_contra hc; rw [Nat.floor_of_nonpos (not_le.mp hc).le] at hQ_pos; omega
  have hQ_fl_le : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le hQ_nn
  have hQx : (⌊Q⌋₊ : ℝ) ≤ x := hQ_fl_le.trans (hQ_sqrt.trans
    (Real.sqrt_le_iff.mpr ⟨hx_pos.le, le_self_pow₀ (by linarith) (by norm_num)⟩))
  let N₀ : ℕ := ⌊x⌋₊
  let L_N : ℕ := Nat.log 2 N₀ + 1
  let L_Q : ℕ := Nat.log 2 ⌊Q⌋₊ + 1
  have hS_sub : S_big ⊆ Finset.Ioc P₀ ⌊Q⌋₊ := fun d hd ↦ by
    rcases Finset.mem_filter.mp hd with ⟨hI, hgt⟩
    refine mem_Ioc.mpr ⟨?_, (Finset.mem_Icc.mp hI).2⟩
    by_contra hle
    exact absurd (hgt.trans_le
      ((Nat.cast_le.mpr (not_lt.mp hle)).trans (Nat.floor_le (by positivity)))) (lt_irrefl _)
  have hTI_pt : ∀ d ∈ S_big, ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
      DirichletCharacter.IsPrimitive,
      sSup ((fun y ↦ ‖Ts s χ y‖) '' Set.Icc 2 x) ≤
        10 * τs * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 +
          ∑ i ∈ Finset.range L_N, blkSup s U N₀ d χ i x := by
    intro d hd χ hχ
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hd_x : (d : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2).trans hQx
    have hχ_prim : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
    refine csSup_le ((Set.nonempty_Icc.mpr hx2).image _) ?_
    rintro _ ⟨y, ⟨hy2, hyx⟩, rfl⟩
    have hyN₀ : ⌊y⌋₊ ≤ N₀ := Nat.floor_mono hyx
    have hsplit_T2 :
        (∑ m ∈ Ioc U ⌊y⌋₊, ∑ r ∈ (Ioc U ⌊y⌋₊).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
          αs s U m * βs s r * χ ((m * r : ℕ) : ZMod d)) =
        ∑ i ∈ Finset.range L_N,
          ∑ m ∈ Ioc (2 ^ i * U) (min (2 ^ (i + 1) * U) (N₀ / U)),
            ∑ r ∈ (Ioc U (N₀ / (2 ^ i * U))).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
              αs s U m * βs s r * χ ((m * r : ℕ) : ZMod d) := by
      let g (m : ℕ) : ℂ := ∑ r ∈ (Ioc U ⌊y⌋₊).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
        αs s U m * βs s r * χ ((m * r : ℕ) : ZMod d)
      have hg_eq : (∑ m ∈ Ioc U ⌊y⌋₊, g m) = ∑ m ∈ Ioc U (N₀ / U), g m := by
        have h1 : (∑ m ∈ Ioc U ⌊y⌋₊, g m) = ∑ m ∈ Ioc U N₀, g m :=
          Finset.sum_subset (Ioc_subset_Ioc_right hyN₀) fun m hm hnot ↦
            Finset.sum_eq_zero fun r hr ↦ by
              have hr1 : 1 ≤ r := by have := (mem_Ioc.mp (Finset.mem_filter.mp hr).1).1; omega
              have := (Nat.le_mul_of_pos_right m hr1).trans (Finset.mem_filter.mp hr).2
              rw [mem_Ioc] at hm hnot; omega
        rw [h1]; symm
        exact Finset.sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self N₀ U)) fun m hm hnot ↦
          Finset.sum_eq_zero fun r hr ↦ by
            have hm_gt : N₀ / U < m := by rw [mem_Ioc] at hm hnot; omega
            have hbad : N₀ < m * U := by linarith [(Nat.div_lt_iff_lt_mul hU1).mp hm_gt]
            have hr_ge := (mem_Ioc.mp (Finset.mem_filter.mp hr).1).1.le
            exact absurd (hbad.trans_le (Nat.mul_le_mul_left m hr_ge))
              (not_lt.mpr ((Finset.mem_filter.mp hr).2.trans hyN₀))
      rw [hg_eq]
      have hbi := biUnion_Ioc_pow_two_mul U (Nat.log 2 N₀)
      have hdisj := pairwiseDisjoint_Ioc_pow_two_mul U (Nat.log 2 N₀)
      have hpow_N : N₀ < 2 ^ L_N := Nat.lt_pow_succ_log_self one_lt_two N₀
      have hsub_u : Ioc U (N₀ / U) = (Finset.range L_N).biUnion
          (fun i ↦ Ioc (2 ^ i * U) (min (2 ^ (i + 1) * U) (N₀ / U))) := by
        ext m; simp only [mem_Ioc, mem_biUnion, mem_range]
        constructor
        · rintro ⟨hm1, hm2⟩
          have hm_in : m ∈ Ioc U (2 ^ L_N * U) := mem_Ioc.mpr ⟨hm1, hm2.trans
            ((Nat.div_le_self N₀ U).trans (hpow_N.le.trans (Nat.le_mul_of_pos_right _ hU1)))⟩
          rw [← hbi, mem_biUnion] at hm_in
          rcases hm_in with ⟨i, hi, hmi⟩
          exact ⟨i, by simpa [L_N] using hi, (mem_Ioc.mp hmi).1, le_min (mem_Ioc.mp hmi).2 hm2⟩
        · rintro ⟨i, _, hm1, hm2⟩
          exact ⟨(Nat.le_mul_of_pos_left U (pow_pos Nat.two_pos i)).trans_lt hm1,
            hm2.trans (min_le_right _ _)⟩
      rw [hsub_u, Finset.sum_biUnion fun i₁ hi₁ i₂ hi₂ hne ↦ (hdisj hi₁ hi₂ hne).mono
        (Ioc_subset_Ioc_right (min_le_left _ _)) (Ioc_subset_Ioc_right (min_le_left _ _))]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := by
        have hlt := (mem_Ioc.mp hm).1
        have hpos := Nat.mul_pos (pow_pos Nat.two_pos i) hU1
        omega
      refine Finset.sum_congr (by
        ext r; simp only [mem_filter, mem_Ioc]
        refine ⟨fun ⟨⟨hr1, _⟩, hmr⟩ ↦ ⟨⟨hr1, (Nat.le_div_iff_mul_le (by positivity)).mpr
          ((mul_comm (2 ^ i * U) r ▸ Nat.mul_le_mul_right r (mem_Ioc.mp hm).1.le).trans
            (hmr.trans hyN₀))⟩, hmr⟩,
          fun ⟨⟨hr1, _⟩, hmr⟩ ↦ ⟨⟨hr1, (Nat.le_mul_of_pos_left r hm1).trans hmr⟩, hmr⟩⟩)
        fun _ _ ↦ rfl
    have htri : ‖Ts s χ y‖ ≤
        ‖Ts s χ y - ∑ m ∈ Ioc U ⌊y⌋₊,
          ∑ r ∈ (Ioc U ⌊y⌋₊).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
            αs s U m * βs s r * χ ((m * r : ℕ) : ZMod d)‖ +
        ‖∑ i ∈ Finset.range L_N,
          ∑ m ∈ Ioc (2 ^ i * U) (min (2 ^ (i + 1) * U) (N₀ / U)),
            ∑ r ∈ (Ioc U (N₀ / (2 ^ i * U))).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
              αs s U m * βs s r * χ ((m * r : ℕ) : ZMod d)‖ := by
      rw [← hsplit_T2]; simpa [sub_add_cancel] using norm_add_le
        (Ts s χ y - ∑ m ∈ Ioc U ⌊y⌋₊,
          ∑ r ∈ (Ioc U ⌊y⌋₊).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
            αs s U m * βs s r * χ ((m * r : ℕ) : ZMod d))
        (∑ m ∈ Ioc U ⌊y⌋₊,
          ∑ r ∈ (Ioc U ⌊y⌋₊).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
            αs s U m * βs s r * χ ((m * r : ℕ) : ZMod d))
    refine htri.trans (add_le_add
      (norm_Ts_sub_typeII_le hs hd2 hχ_prim hx20 hy2 hyx hd_x hU1 hUx) ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      le_csSup (bddAbove_typeII_blk χ (αs s U) (βs s) U (2 ^ i * U) (min (2 ^ (i + 1) * U) (N₀ / U))
        (N₀ / (2 ^ i * U)) x) ⟨y, ⟨hy2, hyx⟩, rfl⟩)
  have hsum_split :
      (∑ d ∈ S_big, (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive,
          sSup ((fun y ↦ ‖Ts s χ y‖) '' Set.Icc 2 x)) ≤
      (∑ d ∈ S_big, 10 * τs * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2) +
      ∑ i ∈ Finset.range L_N, ∑ d ∈ Finset.Ioc P₀ ⌊Q⌋₊, (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive, blkSup s U N₀ d χ i x := by
    have hpt1 : ∀ d ∈ S_big, (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive,
          sSup ((fun y ↦ ‖Ts s χ y‖) '' Set.Icc 2 x) ≤
        10 * τs * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 +
        (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            ∑ i ∈ Finset.range L_N, blkSup s U N₀ d χ i x := fun d hd ↦ by
      have hd1 : 1 ≤ d := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega
      have hs := Finset.sum_le_sum fun χ hχ ↦ hTI_pt d hd χ hχ
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
      have hmul := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (d.totient : ℝ)⁻¹)
      rw [mul_add, ← mul_assoc] at hmul
      calc (d.totient : ℝ)⁻¹ * ∑ χ ∈ _, sSup _
          ≤ ((d.totient : ℝ)⁻¹ * (((Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                DirichletCharacter.IsPrimitive).card : ℝ)) *
              (10 * τs * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2) +
            (d.totient : ℝ)⁻¹ * ∑ χ ∈ _, ∑ i ∈ Finset.range L_N,
              blkSup s U N₀ d χ i x := by simpa only [mul_assoc] using hmul
        _ ≤ 10 * τs * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 +
            (d.totient : ℝ)⁻¹ * ∑ χ ∈ _, ∑ i ∈ Finset.range L_N,
              blkSup s U N₀ d χ i x :=
            add_le_add ((mul_le_mul_of_nonneg_right
              (Chebyshev.inv_totient_mul_card_primitive_le_one hd1) (by positivity)).trans_eq (one_mul _))
              le_rfl
    refine (Finset.sum_le_sum hpt1).trans ?_
    rw [Finset.sum_add_distrib]; refine add_le_add le_rfl ?_
    calc ∑ d ∈ S_big, (d.totient : ℝ)⁻¹ * ∑ χ ∈ _, ∑ i ∈ Finset.range L_N, _
        = ∑ i ∈ Finset.range L_N, ∑ d ∈ S_big, (d.totient : ℝ)⁻¹ * ∑ χ ∈ _, _ := by
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (DirichletCharacter ℂ _)).filter _),
            Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ i ∈ Finset.range L_N, ∑ d ∈ Finset.Ioc P₀ ⌊Q⌋₊, (d.totient : ℝ)⁻¹ * ∑ χ ∈ _, _ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun d _ _ ↦
            mul_nonneg (by positivity) (Finset.sum_nonneg fun χ _ ↦ (norm_nonneg _).trans
              (le_csSup (bddAbove_typeII_blk χ (αs s U) (βs s) U _ _ _ x) ⟨2, ⟨le_rfl, hx2⟩, rfl⟩))
  have hlog2_lb : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hL_N_le : (L_N : ℝ) ≤ 2 * Real.log x := by
    have hpow : ((2 ^ Nat.log 2 N₀ : ℕ) : ℝ) ≤ x :=
      (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr (by linarith)).ne' :
        ((2 ^ Nat.log 2 N₀ : ℕ) : ℝ) ≤ N₀).trans (Nat.floor_le hx_pos.le)
    push_cast at hpow
    have hlp := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlp; dsimp [L_N]; push_cast; nlinarith
  have hL_Q_le : (L_Q : ℝ) ≤ 2 * Real.log x := by
    have hpow : ((2 ^ Nat.log 2 ⌊Q⌋₊ : ℕ) : ℝ) ≤ x :=
      (by exact_mod_cast Nat.pow_log_le_self 2 hQ_pos.ne' :
        ((2 ^ Nat.log 2 ⌊Q⌋₊ : ℕ) : ℝ) ≤ ⌊Q⌋₊).trans hQx
    push_cast at hpow
    have hlp := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlp; dsimp [L_Q]; push_cast; nlinarith
  have hTI_tot : (∑ d ∈ S_big, 10 * τs * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2) ≤
      10 * x / (Real.log x) ^ (A + 2) := by
    have hcard_S : (S_big.card : ℝ) ≤ Q :=
      (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega))).trans
        hQ_fl_le
    have hlog82 : (Real.log x) ^ (8 * A + 82) =
        (Real.log x) ^ (8 * A + 80) * (Real.log x) ^ 2 := by
      rw [← Real.rpow_natCast (Real.log x) 2, ← Real.rpow_add hlogx_pos]
      congr 1; push_cast; ring
    have hpt_d : ∀ d ∈ S_big, 10 * τs * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2 ≤
        10 * τs * (Real.log x) ^ (8 * A + 82) * Real.sqrt Q := fun d hd ↦ by
      have hdQ : (d : ℝ) ≤ Q :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2).trans hQ_fl_le
      have hU_sq : (U : ℝ) ^ 2 ≤ (Real.log x) ^ (8 * A + 80) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hU_le_r 2).trans_eq (by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlogx_pos.le]; congr 1; push_cast; ring)
      calc 10 * τs * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2
          ≤ 10 * τs * (Real.log x) ^ (8 * A + 80) * Real.sqrt Q * (Real.log x) ^ 2 := by gcongr
        _ = 10 * τs * (Real.log x) ^ (8 * A + 82) * Real.sqrt Q := by rw [hlog82]; ring
    have hQ34 : Q * Real.sqrt Q ≤ x ^ (3 / 4 : ℝ) := by
      have h1 : Real.sqrt Q ≤ x ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact (Real.rpow_le_rpow hQ_nn hQ_sqrt (by norm_num)).trans
          (by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; norm_num)
      calc Q * Real.sqrt Q ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) :=
            mul_le_mul (hQ_sqrt.trans_eq (Real.sqrt_eq_rpow x)) h1
              (Real.sqrt_nonneg Q) (by positivity)
        _ = x ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
    have hsum_bd : (∑ d ∈ S_big, 10 * τs * (U : ℝ) ^ 2 * Real.sqrt d * (Real.log x) ^ 2) ≤
        10 * τs * (Real.log x) ^ (8 * A + 82) * x ^ (3 / 4 : ℝ) :=
      (Finset.sum_le_sum hpt_d).trans (by
        rw [sum_const, nsmul_eq_mul]
        calc (S_big.card : ℝ) * (10 * τs * (Real.log x) ^ (8 * A + 82) * Real.sqrt Q)
            ≤ Q * (10 * τs * (Real.log x) ^ (8 * A + 82) * Real.sqrt Q) :=
              mul_le_mul_of_nonneg_right hcard_S (by positivity)
          _ = 10 * τs * (Real.log x) ^ (8 * A + 82) * (Q * Real.sqrt Q) := by ring
          _ ≤ 10 * τs * (Real.log x) ^ (8 * A + 82) * x ^ (3 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left hQ34 (by positivity))
    have hlog_pow : (Real.log x) ^ (8 * A + 82) * (Real.log x) ^ (A + 2) ≤ x ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hlogx_pos]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans (hlog_ti x hx)
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _)]
    calc _ ≤ (10 * τs * (Real.log x) ^ (8 * A + 82) * x ^ (3 / 4 : ℝ)) * (Real.log x) ^ (A + 2) :=
          mul_le_mul_of_nonneg_right hsum_bd (by positivity)
      _ = 10 * τs * x ^ (3 / 4 : ℝ) *
            ((Real.log x) ^ (8 * A + 82) * (Real.log x) ^ (A + 2)) := by ring
      _ ≤ 10 * x ^ (1 / 8 : ℝ) * x ^ (3 / 4 : ℝ) * x ^ (1 / 8 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ (by norm_num))
            (by positivity)) hlog_pow (by positivity) (by positivity)
      _ = 10 * x := by
          rw [mul_assoc 10, ← Real.rpow_add hx_pos, mul_assoc, ← Real.rpow_add hx_pos]
          norm_num
  have hE_tot : 4 * Q * Real.sqrt x + 3 * x / Real.sqrt U + x / (P₀_r / 2) ≤
      9 * x / (Real.log x) ^ (A + 10) := by
    have h1 : 4 * Q * Real.sqrt x ≤ 4 * x / (Real.log x) ^ (A + 10) := by
      calc 4 * Q * Real.sqrt x ≤ 4 * (Real.sqrt x / (Real.log x) ^ (A + 10)) * Real.sqrt x := by
            gcongr
        _ = 4 * (Real.sqrt x * Real.sqrt x) / (Real.log x) ^ (A + 10) := by ring
        _ = 4 * x / (Real.log x) ^ (A + 10) := by rw [Real.mul_self_sqrt hx_pos.le]
    have hU_sqrt : (Real.log x) ^ (A + 10) ≤ Real.sqrt U := by
      have hpow_le : 2 * (Real.log x) ^ (2 * A + 20) ≤ (Real.log x) ^ (4 * A + 40) := by
        calc 2 * (Real.log x) ^ (2 * A + 20)
            ≤ (Real.log x) ^ (2 * A + 20) * (Real.log x) ^ (2 * A + 20) :=
              mul_le_mul_of_nonneg_right hP₀_r_ge2 (by positivity)
          _ = (Real.log x) ^ (4 * A + 40) := by rw [← Real.rpow_add hlogx_pos]; congr 1; ring
      have hU_sq : ((Real.log x) ^ (A + 10)) ^ 2 ≤ U := by
        rw [← Real.rpow_natCast ((Real.log x) ^ (A + 10)) 2, ← Real.rpow_mul hlogx_pos.le,
          show (A + 10) * (2 : ℕ) = 2 * A + 20 by ring]
        have hflU : (Real.log x) ^ (4 * A + 40) < (U : ℝ) + 1 := Nat.lt_floor_add_one _
        linarith [hflU, hpow_le, hP₀_r_ge2]
      exact Real.le_sqrt_of_sq_le hU_sq
    have h2 : 3 * x / Real.sqrt U ≤ 3 * x / (Real.log x) ^ (A + 10) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlogx_pos _) hU_sqrt
    have h3 : x / (P₀_r / 2) ≤ 2 * x / (Real.log x) ^ (A + 10) := by
      rw [div_div_eq_mul_div, mul_comm x 2]
      exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlogx_pos _)
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hadd : 4 * x / (Real.log x) ^ (A + 10) + 3 * x / (Real.log x) ^ (A + 10) +
        2 * x / (Real.log x) ^ (A + 10) = 9 * x / (Real.log x) ^ (A + 10) := by ring
    linarith
  have hT2_block : ∀ i ∈ Finset.range L_N,
      (∑ d ∈ Finset.Ioc P₀ ⌊Q⌋₊, (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive, blkSup s U N₀ d χ i x) ≤
        (L_Q : ℝ) * (416 * (Real.log x) ^ 4 * (9 * x / (Real.log x) ^ (A + 10)) +
          Q * (48 * (Real.log x) ^ 2 / x ^ 3)) := fun i _ ↦ by
    let M : ℕ := 2 ^ i * U
    let M' : ℕ := min (2 ^ (i + 1) * U) (N₀ / U)
    let R_max : ℕ := N₀ / M
    have hUM : U ≤ M := Nat.le_mul_of_pos_left U (pow_pos Nat.two_pos i)
    have hM' : M' ≤ 2 * M := (min_le_left _ _).trans_eq (by dsimp [M]; ring)
    have hM'_x : (M' : ℝ) ≤ x / U :=
      ((Nat.cast_le.mpr (min_le_right _ _)).trans Nat.cast_div_le).trans
        (div_le_div_of_nonneg_right (Nat.floor_le hx_pos.le) (Nat.cast_nonneg U))
    have hMR : M * R_max ≤ N₀ := Nat.mul_div_le N₀ M
    have hR_x : (R_max : ℝ) ≤ x / U :=
      ((Nat.cast_le.mpr (Nat.div_le_div_left hUM hU1)).trans Nat.cast_div_le).trans
        (div_le_div_of_nonneg_right (Nat.floor_le hx_pos.le) (Nat.cast_nonneg U))
    have hcov_Q : Finset.Ioc P₀ ⌊Q⌋₊ ⊆ (Finset.range L_Q).biUnion
        (fun r ↦ Finset.Ioc (2 ^ r * P₀) (min (2 ^ (r + 1) * P₀) ⌊Q⌋₊)) := fun d hd ↦ by
      have hpowQ : ⌊Q⌋₊ < 2 ^ L_Q := Nat.lt_pow_succ_log_self one_lt_two ⌊Q⌋₊
      have hd_in : d ∈ Finset.Ioc P₀ (2 ^ L_Q * P₀) := mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1,
        (mem_Ioc.mp hd).2.trans (hpowQ.le.trans (Nat.le_mul_of_pos_right _ hP₀_1))⟩
      rw [← biUnion_Ioc_pow_two_mul P₀ (Nat.log 2 ⌊Q⌋₊), mem_biUnion] at hd_in
      rcases hd_in with ⟨r, hr, hdr⟩
      exact mem_biUnion.mpr ⟨r, hr, mem_Ioc.mpr
        ⟨(mem_Ioc.mp hdr).1, le_min (mem_Ioc.mp hdr).2 (mem_Ioc.mp hd).2⟩⟩
    have hdisj_Q : ((Finset.range L_Q : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun r ↦ Finset.Ioc (2 ^ r * P₀) (min (2 ^ (r + 1) * P₀) ⌊Q⌋₊)) :=
      fun r₁ hr₁ r₂ hr₂ hne ↦
        (pairwiseDisjoint_Ioc_pow_two_mul P₀ (Nat.log 2 ⌊Q⌋₊) hr₁ hr₂ hne).mono
          (Ioc_subset_Ioc_right (min_le_left _ _)) (Ioc_subset_Ioc_right (min_le_left _ _))
    have hshell : ∀ r ∈ Finset.range L_Q,
        (∑ d ∈ Finset.Ioc (2 ^ r * P₀) (min (2 ^ (r + 1) * P₀) ⌊Q⌋₊), (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, blkSup s U N₀ d χ i x) ≤
          416 * (Real.log x) ^ 4 * (9 * x / (Real.log x) ^ (A + 10)) +
            Q * (48 * (Real.log x) ^ 2 / x ^ 3) := fun r _ ↦ by
      let D₁ : ℕ := 2 ^ r * P₀
      let D₂ : ℕ := min (2 ^ (r + 1) * P₀) ⌊Q⌋₊
      by_cases hD_le : D₁ ≤ D₂
      · have hD₁_1 : 1 ≤ D₁ := Nat.mul_pos (pow_pos Nat.two_pos r) hP₀_1
        have hD_P₀ : P₀_r / 2 ≤ D₁ := hP₀_ge_half.trans
          (by exact_mod_cast Nat.le_mul_of_pos_left P₀ (pow_pos Nat.two_pos r))
        have hD_2 : D₂ ≤ 2 * D₁ := (min_le_left _ _).trans_eq (by dsimp [D₁]; ring)
        have hD_Q : (D₂ : ℝ) ≤ Q := (Nat.cast_le.mpr (min_le_right _ _)).trans hQ_fl_le
        have hshell_raw := sum_dyadic_shell_typeII_le hx20 (by linarith) hD₁_1 hD_le
          hD_P₀ hD_2 hD_Q hU1 hUM hM' hM'_x hMR hR_x (αs s U) (βs s) (norm_αs_le s U) (norm_βs_le s)
        have hD₂_Q : ((D₂ - D₁ : ℕ) : ℝ) ≤ Q :=
          (Nat.cast_le.mpr (Nat.sub_le D₂ D₁)).trans hD_Q
        have hm1 : 416 * (Real.log x) ^ 4 * (4 * Q * Real.sqrt x + 3 * x / Real.sqrt U +
            x / (P₀_r / 2)) ≤ 416 * (Real.log x) ^ 4 * (9 * x / (Real.log x) ^ (A + 10)) :=
          mul_le_mul_of_nonneg_left hE_tot (by positivity)
        have hm2 : ((D₂ - D₁ : ℕ) : ℝ) * (48 * (Real.log x) ^ 2 / x ^ 3) ≤
            Q * (48 * (Real.log x) ^ 2 / x ^ 3) :=
          mul_le_mul_of_nonneg_right hD₂_Q (by positivity)
        dsimp [blkSup, M, M', R_max]
        linarith
      · rw [Ioc_eq_empty (not_lt.mpr (not_le.mp hD_le).le), Finset.sum_empty]; positivity
    have hsum_r_tot := (Finset.sum_le_sum hshell).trans_eq (by
      rw [sum_const, card_range, nsmul_eq_mul])
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcov_Q fun d _ _ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun χ _ ↦ ?_)).trans
      (by rw [Finset.sum_biUnion hdisj_Q]; exact hsum_r_tot)
    dsimp [blkSup, M, M', R_max]
    exact (norm_nonneg _).trans
      (le_csSup (bddAbove_typeII_blk χ (αs s U) (βs s) U M M' R_max x) ⟨2, ⟨le_rfl, hx2⟩, rfl⟩)
  have hT2_tot :
      (∑ i ∈ Finset.range L_N, ∑ d ∈ Finset.Ioc P₀ ⌊Q⌋₊, (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive, blkSup s U N₀ d χ i x) ≤
      (14976 + 192) * x / (Real.log x) ^ (A + 2) := by
    have hsum1 : ∑ i ∈ Finset.range L_N, _ ≤
        (L_N : ℝ) * ((L_Q : ℝ) * (416 * (Real.log x) ^ 4 * (9 * x / (Real.log x) ^ (A + 10)) +
          Q * (48 * (Real.log x) ^ 2 / x ^ 3))) :=
      (Finset.sum_le_sum hT2_block).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul])
    have hLQ_LN : (L_N : ℝ) * (L_Q : ℝ) ≤ 4 * (Real.log x) ^ 2 := by
      have h1 : 0 ≤ (L_N : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ (L_Q : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hmain_p : 4 * (Real.log x) ^ 2 *
        (416 * (Real.log x) ^ 4 * (9 * x / (Real.log x) ^ (A + 10))) ≤
        14976 * x / (Real.log x) ^ (A + 2) := by
      have hexp_eq : (Real.log x) ^ 2 * (Real.log x) ^ 4 * (Real.log x) ^ (A + 2) ≤
          (Real.log x) ^ (A + 10) := by
        rw [← Real.rpow_natCast (Real.log x) 2, ← Real.rpow_natCast (Real.log x) 4,
          ← Real.rpow_add hlogx_pos, ← Real.rpow_add hlogx_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      calc 4 * (Real.log x) ^ 2 * (416 * (Real.log x) ^ 4 * (9 * x)) * (Real.log x) ^ (A + 2)
          = 14976 * x * ((Real.log x) ^ 2 * (Real.log x) ^ 4 * (Real.log x) ^ (A + 2)) := by ring
        _ ≤ 14976 * x * (Real.log x) ^ (A + 10) :=
            mul_le_mul_of_nonneg_left hexp_eq (by positivity)
    have herr_p : 4 * (Real.log x) ^ 2 * (Q * (48 * (Real.log x) ^ 2 / x ^ 3)) ≤
        192 * x / (Real.log x) ^ (A + 2) := by
      have hQ_x : Q ≤ x := hQ_sqrt.trans (Real.sqrt_le_iff.mpr ⟨hx_pos.le, le_self_pow₀ (by linarith) (by norm_num)⟩)
      have hlog_bd : (Real.log x) ^ (A + 6) ≤ x ^ 3 := by
        have h1 : (Real.log x) ^ (A + 6) ≤ (Real.log x) ^ (9 * A + 85) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have h2 : x ^ (1 / 8 : ℝ) ≤ x ^ 3 := by
          rw [← Real.rpow_natCast x 3]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact h1.trans ((hlog_ti x hx).trans h2)
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _)]
      calc 4 * (Real.log x) ^ 2 * (Q * (48 * (Real.log x) ^ 2 / x ^ 3)) * (Real.log x) ^ (A + 2)
          = 192 * Q * ((Real.log x) ^ 2 * (Real.log x) ^ 2 * (Real.log x) ^ (A + 2)) / x ^ 3 := by
            ring
        _ ≤ 192 * x * (Real.log x) ^ (A + 6) / x ^ 3 := by
            gcongr; rw [← Real.rpow_natCast (Real.log x) 2, ← Real.rpow_add hlogx_pos,
              ← Real.rpow_add hlogx_pos]; exact le_of_eq (by congr 1; push_cast; ring)
        _ ≤ 192 * x * x ^ 3 / x ^ 3 := by gcongr
        _ = 192 * x := by field_simp
    calc ∑ i ∈ Finset.range L_N, _
        ≤ (L_N : ℝ) * (L_Q : ℝ) * (416 * (Real.log x) ^ 4 * (9 * x / (Real.log x) ^ (A + 10)) +
            Q * (48 * (Real.log x) ^ 2 / x ^ 3)) := hsum1.trans_eq (by ring)
      _ ≤ 4 * (Real.log x) ^ 2 * (416 * (Real.log x) ^ 4 * (9 * x / (Real.log x) ^ (A + 10)) +
            Q * (48 * (Real.log x) ^ 2 / x ^ 3)) :=
          mul_le_mul_of_nonneg_right hLQ_LN (by positivity)
      _ = 4 * (Real.log x) ^ 2 * (416 * (Real.log x) ^ 4 * (9 * x / (Real.log x) ^ (A + 10))) +
            4 * (Real.log x) ^ 2 * (Q * (48 * (Real.log x) ^ 2 / x ^ 3)) := by ring
      _ ≤ 14976 * x / (Real.log x) ^ (A + 2) + 192 * x / (Real.log x) ^ (A + 2) :=
          add_le_add hmain_p herr_p
      _ = (14976 + 192) * x / (Real.log x) ^ (A + 2) := by ring
  refine hsum_split.trans ((add_le_add hTI_tot hT2_tot).trans ?_)
  have h_num : (10 : ℝ) + (14976 + 192) ≤ 20000 := by norm_num
  rw [← add_div, ← add_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h_num hx_pos.le) (by positivity)

end BVMu

#print axioms BVMu.norm_Ts_sub_typeII_le
#print axioms BVMu.exists_large_conductor_Ts_sup_le
