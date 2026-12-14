/-
# A cota do vazamento: o teorema final   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".

DEFINIÇÕES (de eh_longa/CorteSuave.lean)
  corteSuave χ ℓ k = ln k · χ(ln k / ℓ),  escala c N = (ln(N+2))^c,
  somaG h N = Σ_{n ≤ N} Λ(n)·gV h (n+2)  (o vazamento),
  VazPequeno corte : para todo η > 0, |somaG (corte N) N| ≤ η·N para N grande.

O QUE ESTÁ PROVADO (hipóteses no enunciado)
  * `diadico`           : soma diádica (blocos (A, 2A] a partir de A*, cabeça e pontos extras).
  * `vazamento_pequeno` : para 0 < c < α, 2c < β − α, β < 1, 0 < ζ < 1, χ limitada com
        χ(s) = 0 para s ≥ 1,
        BilinearLichtman α β ζ  ∧  BVMoebius  ⟹  VazPequeno (fun N => corteSuave χ (escala c N)).
  * `cota_do_vazamento` : o mesmo para 0 < c < 1/6, com α = c + δ, β = 1/2 − δ, δ = (1/6 − c)/2,
        ζ = 3/4.
  * `gemeos_da_cota`    : EHLonga c ∧ BilinearLichtman ∧ BVMoebius ⟹ infinitos primos gêmeos
        (para 0 < c < 1/6 e χ do corte suave de CorteSuave.lean).

HIPÓTESES (não provadas aqui)
  * BilinearLichtman α β ζ : Lichtman (arXiv 2611.28392), Lema 6.2 + Proposições 8.2 e 9.1, com o
    deslocamento 2 no lugar de 1 (transferência escrita no Paper 11 de Leo, §3).
  * BVMoebius : Lichtman, Lema 5.4 (Bombieri–Vinogradov para μ com peso τ₄),
    de Murty–Vatwani, J. Ramanujan Math. Soc. 33 (2018), Prop. 3.
  * EHLonga c : a hipótese de Elliott–Halberstam longa de eh_longa/GemeosDaEHLonga.lean
    (só no corolário dos gêmeos).
-/
import VazamentoBlocoEps
import Mathlib.Tactic

open Filter Topology MostradoresEHLonga

namespace CotaDoVazamento

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-! ## 1. A soma diádica -/

theorem diadico {a : ℕ → ℝ} {N Astar : ℕ} {ε P₀ : ℝ} (hε : 0 ≤ ε) (hP₀ : 0 ≤ P₀)
    (hAs : 1 ≤ Astar)
    (hblk : ∀ A, Astar ≤ A → 2 * A ≤ N → |∑ n ∈ Finset.Ioc A (2 * A), a n| ≤ ε * A)
    (hpt : ∀ n, 1 ≤ n → n ≤ N → |a n| ≤ P₀) :
    ∀ m, m ≤ N → |∑ n ∈ Finset.Icc 1 m, a n| ≤ ε * m + 2 * Astar * P₀ + P₀ * Nat.log 2 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hmN
    have hlog0 : (0 : ℝ) ≤ P₀ * Nat.log 2 m := mul_nonneg hP₀ (Nat.cast_nonneg _)
    have hεm : 0 ≤ ε * m := mul_nonneg hε (Nat.cast_nonneg _)
    by_cases hm : m < 2 * Astar
    · have h1 : |∑ n ∈ Finset.Icc 1 m, a n| ≤ m * P₀ := by
        calc |∑ n ∈ Finset.Icc 1 m, a n| ≤ ∑ n ∈ Finset.Icc 1 m, |a n| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ n ∈ Finset.Icc 1 m, P₀ := Finset.sum_le_sum fun n hn =>
              hpt n (Finset.mem_Icc.mp hn).1 ((Finset.mem_Icc.mp hn).2.trans hmN)
          _ = m * P₀ := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      have h2 : (m : ℝ) * P₀ ≤ 2 * Astar * P₀ := by
        apply mul_le_mul_of_nonneg_right _ hP₀
        have : (m : ℝ) < 2 * Astar := by exact_mod_cast hm
        linarith
      linarith
    · push Not at hm
      set A := m / 2 with hA
      have hAs' : Astar ≤ A := by omega
      have h2A : 2 * A ≤ m := by omega
      have hm2 : m ≤ 2 * A + 1 := by omega
      have hAm : A < m := by omega
      have hsplit : ∑ n ∈ Finset.Icc 1 m, a n
          = ∑ n ∈ Finset.Icc 1 A, a n + ∑ n ∈ Finset.Ioc A (2 * A), a n
            + ∑ n ∈ Finset.Ioc (2 * A) m, a n := by
        rw [Icc_um_eq_Ioc, Icc_um_eq_Ioc, ← Finset.sum_Ioc_consecutive a (Nat.zero_le (2 * A)) h2A,
          ← Finset.sum_Ioc_consecutive a (Nat.zero_le A) (by omega : A ≤ 2 * A)]
      have hlast : |∑ n ∈ Finset.Ioc (2 * A) m, a n| ≤ P₀ := by
        rcases (show m = 2 * A ∨ m = 2 * A + 1 by omega) with h | h
        · rw [h, Finset.Ioc_self, Finset.sum_empty, abs_zero]; exact hP₀
        · have e : Finset.Ioc (2 * A) m = {m} := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
          rw [e, Finset.sum_singleton]
          exact hpt m (by omega) hmN
      have hih := ih A hAm (by omega)
      have hblkA := hblk A hAs' (by omega)
      have hlog : (Nat.log 2 A : ℝ) + 1 ≤ Nat.log 2 m := by
        have h1 : Nat.log 2 A = Nat.log 2 m - 1 := by rw [hA, Nat.log_div_base]
        have h2 : 0 < Nat.log 2 m := Nat.log_pos (by norm_num) (by omega)
        have : Nat.log 2 A + 1 ≤ Nat.log 2 m := by omega
        exact_mod_cast this
      have hAr : (2 * A : ℝ) ≤ m := by exact_mod_cast h2A
      rw [hsplit]
      have h3 : ε * (2 * A) ≤ ε * m := mul_le_mul_of_nonneg_left hAr hε
      have h4 : P₀ * ((Nat.log 2 A : ℝ) + 1) ≤ P₀ * Nat.log 2 m := mul_le_mul_of_nonneg_left hlog hP₀
      calc |∑ n ∈ Finset.Icc 1 A, a n + ∑ n ∈ Finset.Ioc A (2 * A), a n
            + ∑ n ∈ Finset.Ioc (2 * A) m, a n|
          ≤ |∑ n ∈ Finset.Icc 1 A, a n| + |∑ n ∈ Finset.Ioc A (2 * A), a n|
            + |∑ n ∈ Finset.Ioc (2 * A) m, a n| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ (ε * A + 2 * Astar * P₀ + P₀ * Nat.log 2 A) + ε * A + P₀ :=
            add_le_add (add_le_add hih hblkA) hlast
        _ ≤ ε * m + 2 * Astar * P₀ + P₀ * Nat.log 2 m := by nlinarith

/-! ## 2. O corte suave -/

theorem escala_pos (c : ℝ) (N : ℕ) : 0 < escala c N := by
  unfold escala
  apply Real.rpow_pos_of_pos
  apply Real.log_pos
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

theorem corte_fatos {χ : ℝ → ℝ} {Mχ c : ℝ} (hχ : ∀ s, |χ s| ≤ Mχ)
    (hdir : ∀ s, 1 ≤ s → χ s = 0) (N : ℕ) :
    (∀ k : ℕ, Real.exp (escala c N) ≤ k → corteSuave χ (escala c N) k = 0) ∧
    (∀ k, |corteSuave χ (escala c N) k| ≤ |Mχ| * escala c N) ∧
    1 ≤ Real.exp (escala c N) := by
  have hℓ0 := escala_pos c N
  set ℓ := escala c N with hℓ
  have hzero : ∀ k : ℕ, Real.exp ℓ ≤ k → corteSuave χ ℓ k = 0 := by
    intro k hk
    unfold corteSuave
    have hlog : ℓ ≤ Real.log k := by
      calc ℓ = Real.log (Real.exp ℓ) := (Real.log_exp ℓ).symm
        _ ≤ Real.log k := Real.log_le_log (Real.exp_pos _) hk
    rw [hdir _ (by rw [le_div_iff₀ hℓ0]; linarith), mul_zero]
  refine ⟨hzero, ?_, Real.one_le_exp hℓ0.le⟩
  intro k
  have hM : 0 ≤ |Mχ| := abs_nonneg _
  by_cases hk : Real.exp ℓ ≤ k
  · rw [hzero k hk, abs_zero]; positivity
  · push Not at hk
    unfold corteSuave
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0]; simp; positivity
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hpos
      have hl0 : 0 ≤ Real.log k := Real.log_nonneg hk1
      have hl : Real.log k ≤ ℓ := by
        calc Real.log k ≤ Real.log (Real.exp ℓ) := Real.log_le_log (by linarith) hk.le
          _ = ℓ := Real.log_exp ℓ
      rw [abs_mul, abs_of_nonneg hl0]
      calc Real.log k * |χ (Real.log k / ℓ)| ≤ ℓ * |Mχ| :=
            mul_le_mul hl ((hχ _).trans (le_abs_self _)) (abs_nonneg _) hℓ0.le
        _ = |Mχ| * ℓ := by ring

theorem escala_le {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {N A : ℕ} (hA : 2 ≤ A)
    (hA2 : (N : ℝ) + 2 ≤ (A : ℝ) ^ 2) : escala c N ≤ 3 * (Real.log A) ^ c := by
  unfold escala
  have hlA : 0 < Real.log A := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have h0 : 0 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)
  have h1 : Real.log ((N : ℝ) + 2) ≤ 2 * Real.log A := by
    calc Real.log ((N : ℝ) + 2) ≤ Real.log ((A : ℝ) ^ 2) := Real.log_le_log (by positivity) hA2
      _ = 2 * Real.log A := by rw [Real.log_pow]; push_cast; ring
  calc (Real.log ((N : ℝ) + 2)) ^ c ≤ (2 * Real.log A) ^ c := Real.rpow_le_rpow h0 h1 hc0.le
    _ = 2 ^ c * (Real.log A) ^ c := Real.mul_rpow (by norm_num) hlA.le
    _ ≤ 3 * (Real.log A) ^ c := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hlA.le c)
        calc (2 : ℝ) ^ c ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1
          _ = 2 := Real.rpow_one 2
          _ ≤ 3 := by norm_num

theorem abs_gV_floor {h : ℕ → ℝ} {Y Hm : ℝ} (hY : ∀ k : ℕ, Y ≤ k → h k = 0)
    (hH : ∀ k, |h k| ≤ Hm) (v : ℕ) : |gV h v| ≤ Hm * ⌊Y⌋₊ := by
  have hHm : 0 ≤ Hm := (abs_nonneg _).trans (hH 0)
  have h1 := abs_gV_le hY hH v
  have h2 := tauY_le Y v
  have h3 : ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (if k ∣ v then (1 : ℝ) else 0) ≤ ⌊Y⌋₊ := by
    calc ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (if k ∣ v then (1 : ℝ) else 0)
        ≤ ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = ⌊Y⌋₊ := by simp
  calc |gV h v| ≤ Hm * ((v.divisors.filter (fun k : ℕ => (k : ℝ) < Y)).card : ℝ) := h1
    _ = Hm * tauY Y v := rfl
    _ ≤ Hm * ⌊Y⌋₊ := mul_le_mul_of_nonneg_left (h2.trans h3) hHm

/-! ## 3. O resto da soma diádica é o(N) -/

/-- A cota do resto (cabeça e pontos extras). -/
noncomputable def restoD (c Mχ : ℝ) (A₀ : ℕ) (N : ℕ) : ℝ :=
  2 * ((A₀ + ⌈Real.sqrt ((N : ℝ) + 2)⌉₊ + 1 : ℕ) : ℝ) *
      (Real.log N * (|Mχ| * escala c N * ⌊Real.exp (escala c N)⌋₊))
    + Real.log N * (|Mχ| * escala c N * ⌊Real.exp (escala c N)⌋₊) * Nat.log 2 N

theorem Peq_restoD {c Mχ : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (A₀ : ℕ) : Peq (restoD c Mχ A₀) := by
  have hK3a := K3 (C := 4 * |Mχ| * (A₀ + 2) + 4 * |Mχ|) (by positivity) (θ := 0) (D := 2)
    (γ := c) (by norm_num) (by norm_num) hc1 3
  have hK3b := K3 (C := 8 * |Mχ|) (by positivity) (θ := 1 / 2) (D := 2) (γ := c) (by norm_num)
    (by norm_num) hc1 2
  refine Peq_le (Peq_add hK3a hK3b) ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hu1 : 1 ≤ Real.log N := by
    have := Real.add_one_le_exp 1
    have h3 : Real.exp 1 ≤ N := by
      have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log N := Real.log_le_log (Real.exp_pos _) h3
  set u := Real.log (N : ℝ) with hudef
  have hu0 : 0 ≤ u := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  -- ℓ ≤ 2 u^c ≤ 2u
  have hℓ : escala c N ≤ 2 * u ^ c := by
    unfold escala
    have h1 : Real.log ((N : ℝ) + 2) ≤ 2 * u := by
      calc Real.log ((N : ℝ) + 2) ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
        _ = 2 * u := by rw [Real.log_pow]; push_cast; ring
    have h0 : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
    calc (Real.log ((N : ℝ) + 2)) ^ c ≤ (2 * u) ^ c := Real.rpow_le_rpow h0 h1 hc0.le
      _ = 2 ^ c * u ^ c := Real.mul_rpow (by norm_num) hu0
      _ ≤ 2 * u ^ c := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hu0 c)
          calc (2 : ℝ) ^ c ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1.le
            _ = 2 := Real.rpow_one 2
  have hℓ0 := (escala_pos c N).le
  have hcu : u ^ c ≤ u := rpow_le_self' hu1 hc1.le
  have hfl : (⌊Real.exp (escala c N)⌋₊ : ℝ) ≤ Real.exp (2 * u ^ c) :=
    (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr hℓ)
  have hP₀ : Real.log N * (|Mχ| * escala c N * ⌊Real.exp (escala c N)⌋₊)
      ≤ 2 * |Mχ| * u ^ 2 * Real.exp (2 * u ^ c) := by
    calc u * (|Mχ| * escala c N * ⌊Real.exp (escala c N)⌋₊)
        ≤ u * (|Mχ| * (2 * u) * Real.exp (2 * u ^ c)) := by
          apply mul_le_mul_of_nonneg_left _ hu0
          apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) hfl
            (Nat.cast_nonneg _) (by positivity)
      _ = 2 * |Mχ| * u ^ 2 * Real.exp (2 * u ^ c) := by ring
  have hP₀0 : 0 ≤ Real.log N * (|Mχ| * escala c N * ⌊Real.exp (escala c N)⌋₊) :=
    mul_nonneg hu0 (by positivity)
  -- ⌈√(N+2)⌉ ≤ 2 exp(u/2) + 1
  have hsq : (⌈Real.sqrt ((N : ℝ) + 2)⌉₊ : ℝ) ≤ 2 * Real.exp (u / 2) + 1 := by
    have h1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg ((N : ℝ) + 2))
    have h2 : Real.sqrt ((N : ℝ) + 2) ≤ 2 * Real.exp (u / 2) := by
      have e : Real.exp (u / 2) = Real.sqrt N := by
        rw [← sqrt_exp, Real.exp_log hN0]
      rw [e]
      calc Real.sqrt ((N : ℝ) + 2) ≤ Real.sqrt (4 * N) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt N := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
    linarith
  have hlog2 : (Nat.log 2 N : ℝ) ≤ 2 * u := by
    have h1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 : ℝ) ^ Nat.log 2 N) ≤ N := by exact_mod_cast h1
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h4 : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
    nlinarith
  have hE := Real.exp_pos (2 * u ^ c)
  have hu23 : u ^ 2 ≤ u ^ 3 := by nlinarith
  unfold restoD
  push_cast
  set P₀ := Real.log N * (|Mχ| * escala c N * ⌊Real.exp (escala c N)⌋₊) with hP₀def
  have hA0 : (0 : ℝ) ≤ A₀ := Nat.cast_nonneg _
  have hX : 2 * ((A₀ : ℝ) + ⌈Real.sqrt ((N : ℝ) + 2)⌉₊ + 1) * P₀
      ≤ 2 * ((A₀ : ℝ) + (2 * Real.exp (u / 2) + 1) + 1) * (2 * |Mχ| * u ^ 2 * Real.exp (2 * u ^ c)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hP₀ hP₀0 (by positivity)
  have hYv : P₀ * Nat.log 2 N ≤ (2 * |Mχ| * u ^ 2 * Real.exp (2 * u ^ c)) * (2 * u) :=
    mul_le_mul hP₀ hlog2 (Nat.cast_nonneg _) (by positivity)
  have e1 : Real.exp (1 / 2 * u + 2 * u ^ c) = Real.exp (u / 2) * Real.exp (2 * u ^ c) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (0 * u + 2 * u ^ c) = Real.exp (2 * u ^ c) := by ring_nf
  rw [e1, e2]
  have hM := abs_nonneg Mχ
  have h5 : 0 ≤ |Mχ| * Real.exp (2 * u ^ c) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hu23 h5, mul_nonneg hA0 h5, Real.exp_pos (u / 2)]

/-! ## 4. O teorema -/

theorem vazamento_pequeno {c α β ζ : ℝ} (hc : 0 < c) (hcα : c < α) (hαβ : 2 * c < β - α)
    (hβ1 : β < 1) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hbilL : BilinearLichtman α β ζ)
    (hBV : BVMoebius) {χ : ℝ → ℝ} {Mχ : ℝ} (hχ : ∀ s, |χ s| ≤ Mχ)
    (hdir : ∀ s, 1 ≤ s → χ s = 0) :
    VazPequeno (fun N => corteSuave χ (escala c N)) := by
  have hc1 : c < 1 := by linarith
  intro η hη
  obtain ⟨A₀, hA₀⟩ := Filter.eventually_atTop.mp
    (bloco_eps (M := Mχ) hc hcα hαβ hβ1 hζ0 hζ1 hbilL hBV (η / 2) (by linarith))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (Peq_restoD (Mχ := Mχ) hc hc1 (A₀ + 2) (η / 2)
    (by linarith))
  refine ⟨N₁, fun N hN => ?_⟩
  obtain ⟨hzero, hbound, hY1⟩ := corte_fatos (c := c) hχ hdir N
  set ℓ := escala c N with hℓ
  set h := corteSuave χ ℓ with hhdef
  set Astar := (A₀ + 2) + ⌈Real.sqrt ((N : ℝ) + 2)⌉₊ + 1 with hAsdef
  set P₀ := Real.log N * (|Mχ| * ℓ * ⌊Real.exp ℓ⌋₊) with hP₀def
  have hHm0 : 0 ≤ |Mχ| * ℓ := mul_nonneg (abs_nonneg _) (escala_pos c N).le
  have hP₀0 : 0 ≤ P₀ := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [hP₀def, h0]; simp
    · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hpos)) (by positivity)
  have hblk : ∀ A, Astar ≤ A → 2 * A ≤ N →
      |∑ n ∈ Finset.Ioc A (2 * A), Λ n * gV h (n + 2)| ≤ η / 2 * A := by
    intro A hA _
    have hA2 : 2 ≤ A := by omega
    have hAsq : (N : ℝ) + 2 ≤ (A : ℝ) ^ 2 := by
      have h1 : Real.sqrt ((N : ℝ) + 2) ≤ ⌈Real.sqrt ((N : ℝ) + 2)⌉₊ := Nat.le_ceil _
      have h2 : ((⌈Real.sqrt ((N : ℝ) + 2)⌉₊ : ℕ) : ℝ) ≤ A := by exact_mod_cast (by omega :
        ⌈Real.sqrt ((N : ℝ) + 2)⌉₊ ≤ A)
      have h3 : Real.sqrt ((N : ℝ) + 2) ≤ A := h1.trans h2
      have h4 : (0 : ℝ) ≤ (N : ℝ) + 2 := by positivity
      calc (N : ℝ) + 2 = Real.sqrt ((N : ℝ) + 2) ^ 2 := (Real.sq_sqrt h4).symm
        _ ≤ (A : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
    have hℓA := escala_le hc hc1.le hA2 hAsq (N := N)
    have hYu : Real.exp ℓ ≤ Real.exp (3 * (Real.log A) ^ c) := Real.exp_le_exp.mpr hℓA
    have hHm : |Mχ| * ℓ ≤ 3 * (|Mχ| + 1) * (Real.log A) ^ c := by
      have hlA : 0 ≤ (Real.log A) ^ c := Real.rpow_nonneg (Real.log_nonneg (by
        exact_mod_cast (show 1 ≤ A by omega))) c
      have := mul_le_mul_of_nonneg_left hℓA (abs_nonneg Mχ)
      nlinarith
    exact hA₀ A (by omega) h (Real.exp ℓ) (|Mχ| * ℓ) hzero hbound hY1 hYu hHm
  have hpt : ∀ n, 1 ≤ n → n ≤ N → |Λ n * gV h (n + 2)| ≤ P₀ := by
    intro n hn1 hnN
    rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 : Λ n ≤ Real.log N :=
      ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn1)
        (by exact_mod_cast hnN))
    have h2 := abs_gV_floor hzero hbound (n + 2)
    exact mul_le_mul h1 h2 (abs_nonneg _) (Real.log_nonneg (by exact_mod_cast hn1.trans hnN))
  have hD := diadico (by linarith) hP₀0 (by omega) hblk hpt N le_rfl
  have hR := hN₁ N hN
  unfold restoD at hR
  show |somaG h N| ≤ η * N
  unfold somaG
  have e : ((A₀ + 2 + ⌈Real.sqrt ((N : ℝ) + 2)⌉₊ + 1 : ℕ) : ℝ) = (Astar : ℝ) := by rw [hAsdef]
  rw [e] at hR
  linarith

/-! ## 5. Os corolários -/

theorem cota_do_vazamento {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6)
    (hbilL : BilinearLichtman (c + (1 / 6 - c) / 2) (1 / 2 - (1 / 6 - c) / 2) (3 / 4))
    (hBV : BVMoebius) {χ : ℝ → ℝ} {Mχ : ℝ} (hχ : ∀ s, |χ s| ≤ Mχ)
    (hdir : ∀ s, 1 ≤ s → χ s = 0) :
    VazPequeno (fun N => corteSuave χ (escala c N)) :=
  vazamento_pequeno hc (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
    hbilL hBV hχ hdir

theorem vaz_por_baixo {corte : ℕ → ℕ → ℝ} (h : VazPequeno corte) : VazPorBaixo corte := by
  intro η hη
  obtain ⟨N₀, hN⟩ := h η hη
  exact ⟨N₀, fun N hN' => (abs_le.mp (hN N hN')).1⟩

theorem chi_limitada {χ χ' : ℝ → ℝ} (h1 : ∀ s, HasDerivAt χ (χ' s) s)
    (hesq : ∀ s, s ≤ 1 / 2 → χ s = 1) (hdir : ∀ s, 1 ≤ s → χ s = 0) :
    ∃ Mχ : ℝ, ∀ s, |χ s| ≤ Mχ := by
  have hcont : Continuous χ := continuous_iff_continuousAt.mpr fun s => (h1 s).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 1, fun s => ?_⟩
  by_cases hs1 : s ≤ 1 / 2
  · rw [hesq s hs1, abs_one]; exact le_max_right _ _
  · by_cases hs2 : 1 ≤ s
    · rw [hdir s hs2, abs_zero]; exact (zero_le_one).trans (le_max_right _ _)
    · push Not at hs1 hs2
      have := hC s ⟨hs1.le, hs2.le⟩
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)

/-- **EH longa + núcleo bilinear de Lichtman (deslocamento 2) + BV para μ ⟹ infinitos gêmeos.** -/
theorem gemeos_da_cota {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c)
    (hbilL : BilinearLichtman (c + (1 / 6 - c) / 2) (1 / 2 - (1 / 6 - c) / 2) (3 / 4))
    (hBV : BVMoebius)
    {χ χ' χ'' : ℝ → ℝ} (h1 : ∀ s, HasDerivAt χ (χ' s) s) (h2 : ∀ s, HasDerivAt χ' (χ'' s) s)
    (hcont : Continuous χ'') (hesq : ∀ s, s ≤ 1 / 2 → χ s = 1) (hdir : ∀ s, 1 ≤ s → χ s = 0)
    (hd12 : χ' (1 / 2) = 0) (hd1 : χ' 1 = 0) :
    ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ (p + 2).Prime := by
  obtain ⟨Mχ, hχ⟩ := chi_limitada h1 hesq hdir
  exact infinitos_gemeos_suave hc (by linarith) hEH h1 h2 hcont hesq hdir hd12 hd1
    (vaz_por_baixo (cota_do_vazamento hc hc6 hbilL hBV hχ hdir))

/-- **A mesma cadeia dá a contagem com a constante de Hardy–Littlewood.** -/
theorem contagem_da_cota {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c)
    (hbilL : BilinearLichtman (c + (1 / 6 - c) / 2) (1 / 2 - (1 / 6 - c) / 2) (3 / 4))
    (hBV : BVMoebius)
    {χ χ' χ'' : ℝ → ℝ} (h1 : ∀ s, HasDerivAt χ (χ' s) s) (h2 : ∀ s, HasDerivAt χ' (χ'' s) s)
    (hcont : Continuous χ'') (hesq : ∀ s, s ≤ 1 / 2 → χ s = 1) (hdir : ∀ s, 1 ≤ s → χ s = 0)
    (hd12 : χ' (1 / 2) = 0) (hd1 : χ' 1 = 0) (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (SS - η) * N ≤ (contaGemeos N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 := by
  obtain ⟨Mχ, hχ⟩ := chi_limitada h1 hesq hdir
  exact contagem_gemeos_suave hc (by linarith) hEH h1 h2 hcont hesq hdir hd12 hd1
    (vaz_por_baixo (cota_do_vazamento hc hc6 hbilL hBV hχ hdir)) η hη

end CotaDoVazamento

#print axioms CotaDoVazamento.diadico
#print axioms CotaDoVazamento.Peq_restoD
#print axioms CotaDoVazamento.vazamento_pequeno
#print axioms CotaDoVazamento.cota_do_vazamento
#print axioms CotaDoVazamento.gemeos_da_cota
#print axioms CotaDoVazamento.contagem_da_cota
