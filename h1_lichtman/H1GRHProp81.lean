/-
# GRH ⟹ Proposição 8.1 de Lichtman   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "use a GRH da openai para provar a Prop81". Este arquivo junta H1GRHBase,
  H1GRHCresc, H1GRHLog, H1GRHInversa, H1GRHEuler, H1GRHEuler2, H1GRHMellin e H1GRHRet e prova
  `GRH ⟹ Prop81 ζ` para 0 < ζ < 1; depois troca a hipótese `Prop81` por `GRH` nos teoremas da
  sub-etapa 1.2 (H1Maiores).

DEFINIÇÕES
  Mf z η m K = (1 + log z)^{26}·(|K| + exp(M1f η · 8^m)) + 2
               (cota de |E_z(s+it)·Zf(s+it)| no retângulo 1 − η ≤ Re s ≤ 2, |Im s| ≤ T).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `cota_Zf`        : GRH, χ primitivo, M3f η (q(Y+3)) ≤ η^{−m}, 1 − η ≤ σ ≤ 2, |y| ≤ Y ⟹
                       |Zf χ (σ+iy)| ≤ |K| + exp(M1f η · 8^m)   (K a constante de `Zf_compacto`).
  * `soma_aspera_le` : GRH, 1 ≤ q ≤ z, z ≥ 3, 0 < η ≤ 1/16, η·log z ≤ 1, M3f η (q(T+|t|+3)) ≤ η^{−m},
                       T ≥ 1, h > 0, D ≥ 2, todo d ∈ (u, v] em [D, 2D] ⟹
                       |Σ_{d∈(u,v]} μ(d)R_z(d)χ(d)d^{−it}|
                         ≤ 8·Mf·(3D)^{2−η}/h + 32·Mf·(3D)³/(hT) + 2h + 2.
  * `prop81_de_GRH`  : 0 < ζ < 1 e GRH ⟹ Prop81 ζ  (com K = 5; escolhas η = (log x)^{−ζ},
                       z = exp((log x)^ζ), T = x³, h = D(log x)^{−A}).
  * `maiores_de_GRH`, `bilinear_de_GRH`, `gemeos_de_GRH`, `assintotica_de_GRH` : os teoremas da
    sub-etapa 1.2 com `GRH` no lugar de `Prop81` (ζ = 3/4 nos dois últimos).

HIPÓTESES (não provadas aqui)
  * `GRH` (enunciado em H1GRHBase).
  * nos corolários, as mesmas de H1Maiores: `MenoresReduzida` (hipótese própria, sub-etapa 1.3),
    `EHLonga`, `BVMoebius`.

DE ONDE VÊM AS HIPÓTESES
  * `GRH`: provada em Lean no repositório openai/math (família 384, commit de 12/12/2026,
    Lean v4.34.1), segundo a documentação lean/docs/384.md; o enunciado é o do arquivo de comparação
    deles (`OAI.NumberTheory.GRH.generalized_riemann_hypothesis`). Não compilamos aquela prova aqui
    (a nossa toolchain é Lean 4.36.0).
  * `MenoresReduzida`, `EHLonga`, `BVMoebius`: ver o cabeçalho de H1Maiores.
-/
import H1GRHRet
import H1Maiores
import Mathlib.Tactic

open Complex Filter
open scoped Real

namespace H1Lichtman

/-! ## 1. As constantes M1f e M3f -/

theorem M1f_eq {η : ℝ} (hη : 0 < η) :
    M1f η = Real.log (1 + 4 / η) + 2 * (Real.log (1 + 1 / η) + Real.pi) := by
  unfold M1f cotaBC
  have e1 : 2 * Real.log (1 + 4 / η) * (η / 4) / (3 * η / 4 - η / 4) = Real.log (1 + 4 / η) := by
    field_simp; ring
  have e2 : (Real.log (1 + 1 / η) + Real.pi) * (3 * η / 4 + η / 4) / (3 * η / 4 - η / 4)
      = 2 * (Real.log (1 + 1 / η) + Real.pi) := by field_simp; ring
  rw [e1, e2]

theorem M3f_le {η P : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) (hP : 1 ≤ P) :
    M3f η P ≤ 10 * Real.log (3 * P) + 6 * (Real.log (1 + 1 / η) + Real.pi) := by
  unfold M3f cotaBC
  rw [show (3 : ℝ) / 8 + η - (1 / 4 + η) = 1 / 8 by ring]
  have h1 : 0 ≤ Real.log (3 * P) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log (1 + 1 / η) := Real.log_nonneg (by linarith [one_div_pos.mpr hη])
  have hp := Real.pi_pos
  nlinarith [mul_nonneg (sub_nonneg.mpr hη1) h1,
    mul_nonneg (sub_nonneg.mpr hη1) (add_nonneg h2 hp.le)]

theorem M3f_mono {η P P' : ℝ} (hη : 0 < η) (hP : 0 < P) (hPP : P ≤ P') :
    M3f η P ≤ M3f η P' := by
  unfold M3f cotaBC
  rw [show (3 : ℝ) / 8 + η - (1 / 4 + η) = 1 / 8 by ring]
  have := Real.log_le_log (by linarith) (show 3 * P ≤ 3 * P' by linarith)
  nlinarith [mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 1 / 4 + η by linarith)]

theorem pot_theta {η m : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ((1 / η) ^ m) ^ (Real.log 8 / Real.log (1 / η)) = 8 ^ m := by
  have h1 : 0 < 1 / η := one_div_pos.mpr hη
  have hl : Real.log (1 / η) ≠ 0 := (Real.log_pos (by rw [lt_div_iff₀ hη]; linarith)).ne'
  rw [← Real.rpow_mul h1.le, Real.rpow_def_of_pos h1,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 8)]
  congr 1
  field_simp

/-! ## 2. A cota de Zf sob GRH -/

theorem cota_Zf (hG : GRH) {Kc : ℝ}
    (hKc : ∀ σ y : ℝ, 3 / 4 ≤ σ → σ ≤ 2 → |y| ≤ 2 →
      ‖Zf (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + (y : ℂ) * I)‖ ≤ Kc)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    {η m Y σ y : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) (hm : 0 ≤ m)
    (hMY : M3f η (q * (Y + 3)) ≤ (1 / η) ^ m) (hσ1 : 1 - η ≤ σ) (hσ2 : σ ≤ 2) (hy : |y| ≤ Y) :
    ‖Zf χ ((σ : ℂ) + (y : ℂ) * I)‖ ≤ |Kc| + Real.exp (M1f η * 8 ^ m) := by
  have hexp0 : 0 ≤ Real.exp (M1f η * 8 ^ m) := (Real.exp_pos _).le
  by_cases hcase : q = 1 ∧ |y| < 2
  · obtain ⟨hq1, hy2⟩ := hcase
    subst hq1
    have hχ1 : χ = 1 := DirichletCharacter.level_one χ
    subst hχ1
    have := hKc σ y (by linarith) hσ2 hy2.le
    linarith [le_abs_self Kc]
  · have hq' : q ≠ 1 ∨ 2 ≤ |y| := by
      by_cases hq1 : q = 1
      · right; by_contra h; exact hcase ⟨hq1, by linarith [not_le.mp h]⟩
      · left; exact hq1
    have hs : q ≠ 1 ∨ ((σ : ℂ) + (y : ℂ) * I ≠ 1 ∧ 0 < ((σ : ℂ) + (y : ℂ) * I).re) := by
      rcases hq' with h | h
      · left; exact h
      · right
        refine ⟨fun h1 => ?_, by rw [linha_re]; linarith⟩
        have := congrArg Complex.im h1
        rw [linha_im, one_im] at this
        rw [this, abs_zero] at h
        linarith
    rw [Zf_eq_inv χ hs]
    have hL := inv_L_GRH hG hχ hη hη1 hq' hσ1
    refine hL.trans ?_
    have hθ0 : 0 ≤ Real.log 8 / Real.log (1 / η) :=
      div_nonneg (Real.log_nonneg (by norm_num))
        (Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith))
    have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    have hP0 : 0 < (q : ℝ) * (|y| + 3) := by
      have := abs_nonneg y
      positivity
    have hmono : M3f η (q * (|y| + 3)) ≤ M3f η (q * (Y + 3)) :=
      M3f_mono hη hP0 (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have hM3pos : 0 ≤ M3f η (q * (|y| + 3)) := by
      have := M3f_ge_one hη (show 3 ≤ (q : ℝ) * (|y| + 3) by nlinarith [abs_nonneg y])
      linarith
    have h1 : M3f η (q * (|y| + 3)) ^ (Real.log 8 / Real.log (1 / η)) ≤ 8 ^ m := by
      calc _ ≤ ((1 / η) ^ m) ^ (Real.log 8 / Real.log (1 / η)) :=
            Real.rpow_le_rpow hM3pos (hmono.trans hMY) hθ0
        _ = 8 ^ m := pot_theta hη (by linarith)
    have h2 : M1f η * M3f η (q * (|y| + 3)) ^ (Real.log 8 / Real.log (1 / η)) ≤ M1f η * 8 ^ m :=
      mul_le_mul_of_nonneg_left h1 (by linarith [M1f_ge_one hη])
    have h3 := Real.exp_le_exp.mpr h2
    linarith [abs_nonneg Kc]

/-! ## 3. A soma áspera para parâmetros fixos -/

/-- A cota de |E_z·Zf| no retângulo. -/
noncomputable def Mf (z η m Kc : ℝ) : ℝ :=
  (1 + Real.log z) ^ 26 * (|Kc| + Real.exp (M1f η * 8 ^ m)) + 2

theorem en_eq_cpow {n : ℕ} (hn : n ≠ 0) (t : ℝ) : en n t = (n : ℂ) ^ (-((t : ℂ) * I)) := by
  unfold en
  rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
  congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg (α := ℝ) n)]
  ring

theorem LSeries_desloc (f : ℕ → ℂ) (t : ℝ) (s : ℂ) :
    LSeries (fun n => f n * en n t) s = LSeries f (s + (t : ℂ) * I) := by
  have hterm : ∀ n : ℕ, LSeries.term (fun n => f n * en n t) s n =
      LSeries.term f (s + (t : ℂ) * I) n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [LSeries.term_zero, LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
      beta_reduce
      rw [en_eq_cpow hn, cpow_add _ _ (Nat.cast_ne_zero.mpr hn), cpow_neg]
      ring
  unfold LSeries
  exact tsum_congr hterm

theorem soma_aspera_le (hG : GRH) {Kc : ℝ}
    (hKc : ∀ σ y : ℝ, 3 / 4 ≤ σ → σ ≤ 2 → |y| ≤ 2 →
      ‖Zf (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + (y : ℂ) * I)‖ ≤ Kc)
    {z η m T h D : ℝ} {u v q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hq : 1 ≤ q) (hqz : (q : ℝ) ≤ z) (hz : 3 ≤ z) (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (hηz : η * Real.log z ≤ 1) (hm : 0 ≤ m)
    (hM3 : M3f η (q * (T + |t| + 3)) ≤ (1 / η) ^ m)
    (hT : 1 ≤ T) (hh : 0 < h) (hD : 2 ≤ D)
    (hI : ∀ d ∈ Finset.Ioc u v, D ≤ d ∧ (d : ℝ) ≤ 2 * D) :
    ‖∑ d ∈ Finset.Ioc u v, ((CotaDoVazamento.nuZ z d : ℝ) : ℂ) * χ (d : ZMod q) * en d t‖ ≤
      8 * Mf z η m Kc * (3 * D) ^ (2 - η) / h + 32 * Mf z η m Kc * (3 * D) ^ 3 / (h * T) +
        (2 * h + 2) := by
  haveI : NeZero q := ⟨by omega⟩
  have hlogz : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
  have hMv2 : 2 ≤ Mf z η m Kc := by
    unfold Mf
    have : 0 ≤ (1 + Real.log z) ^ 26 * (|Kc| + Real.exp (M1f η * 8 ^ m)) :=
      mul_nonneg (pow_nonneg (by linarith) _) (add_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    linarith
  have hD0 : 0 < D := by linarith
  have hR1 : 0 ≤ 8 * Mf z η m Kc * (3 * D) ^ (2 - η) / h :=
    div_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)) hh.le
  have hR2 : 0 ≤ 32 * Mf z η m Kc * (3 * D) ^ 3 / (h * T) :=
    div_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) 3))
      (mul_nonneg hh.le (by linarith))
  have hnorm : ∀ d : ℕ,
      ‖((CotaDoVazamento.nuZ z d : ℝ) : ℂ) * χ (d : ZMod q) * en d t‖ ≤ 1 := by
    intro d
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_en, mul_one]
    calc |CotaDoVazamento.nuZ z d| * ‖χ (d : ZMod q)‖ ≤ 1 * 1 :=
          mul_le_mul (CotaDoVazamento.abs_nuZ_le z d) (DirichletCharacter.norm_le_one χ _)
            (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  -- caso vazio
  rcases le_or_gt v u with hvu | huv
  · rw [Finset.Ioc_eq_empty_of_le hvu, Finset.sum_empty, norm_zero]
    linarith
  have hu1 : u + 1 ∈ Finset.Ioc u v := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hv1 : v ∈ Finset.Ioc u v := Finset.mem_Ioc.mpr ⟨huv, le_rfl⟩
  have hDu : D ≤ (u : ℝ) + 1 := by
    have := (hI _ hu1).1
    push_cast at this
    exact this
  have hvD : (v : ℝ) ≤ 2 * D := (hI _ hv1).2
  have huvR : (u : ℝ) < v := by exact_mod_cast huv
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = (u : ℝ) + 1 / 2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (v : ℝ) + 1 / 2 := ⟨_, rfl⟩
  have hU1 : 1 ≤ U := by rw [hU]; linarith
  have hV3 : V ≤ 3 * D := by rw [hV]; linarith
  have hV0 : 0 < V := by rw [hV]; positivity
  -- caso degenerado: v − u < 2h
  by_cases hdeg : V - U < 2 * h
  · have hcard : ((Finset.Ioc u v).card : ℝ) = (v : ℝ) - u := by
      rw [Nat.card_Ioc, Nat.cast_sub huv.le]
    have hS : ‖∑ d ∈ Finset.Ioc u v,
        ((CotaDoVazamento.nuZ z d : ℝ) : ℂ) * χ (d : ZMod q) * en d t‖ ≤ (v : ℝ) - u := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ d ∈ Finset.Ioc u v, ‖((CotaDoVazamento.nuZ z d : ℝ) : ℂ) * χ (d : ZMod q) * en d t‖
          ≤ ∑ d ∈ Finset.Ioc u v, (1 : ℝ) := Finset.sum_le_sum fun d _ => hnorm d
        _ = (v : ℝ) - u := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    have : (v : ℝ) - u = V - U := by rw [hU, hV]; ring
    linarith
  push Not at hdeg
  have hUV : U + h ≤ V - h := by linarith
  -- o caráter primitivo
  haveI : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  have hχsP : χ.primitiveCharacter.IsPrimitive := DirichletCharacter.primitiveCharacter_isPrimitive χ
  have hqs_le : (χ.conductor : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (by omega) (DirichletCharacter.conductor_dvd_level χ)
  -- a sequência a
  obtain ⟨a, ha_def⟩ : ∃ a : ℕ → ℂ, a = fun n => ((CotaDoVazamento.nuZ z n : ℝ) : ℂ) *
      χ.primitiveCharacter (n : ZMod χ.conductor) * en n t := ⟨_, rfl⟩
  have ha1 : ∀ n, ‖a n‖ ≤ 1 := by
    intro n
    rw [ha_def]
    simp only
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_en, mul_one]
    calc |CotaDoVazamento.nuZ z n| * ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖ ≤ 1 * 1 :=
          mul_le_mul (CotaDoVazamento.abs_nuZ_le z n) (DirichletCharacter.norm_le_one _ _)
            (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hSa : ∑ d ∈ Finset.Ioc u v, ((CotaDoVazamento.nuZ z d : ℝ) : ℂ) * χ (d : ZMod q) * en d t =
      ∑ d ∈ Finset.Ioc u v, a d := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [ha_def]
    by_cases h0 : CotaDoVazamento.nuZ z d = 0
    · simp [h0]
    · have hunit : IsUnit ((d : ℕ) : ZMod q) := by
        by_contra hu
        exact h0 (nuZ_zero_de_nao_unidade hq hqz hu)
      have hcop : Nat.Coprime d q := (ZMod.isUnit_iff_coprime d q).mp hunit
      rw [char_eq_primitivo χ hcop]
  -- a soma ponderada é finita
  have hpeso_out : ∀ n ∉ Finset.Ioc u v, a n * ((peso U V h n : ℝ) : ℂ) = 0 := by
    intro n hn
    rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
    rcases hn with hn | hn
    · have h1 : (n : ℝ) ≤ U := by
        rw [hU]
        have : (n : ℝ) ≤ u := by exact_mod_cast hn
        linarith
      rw [peso_esq hh hUV h1]; simp
    · have h1 : V ≤ (n : ℝ) := by
        rw [hV]
        have : ((v + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show v + 1 ≤ n from hn)
        push_cast at this
        linarith
      rw [peso_dir hh hUV h1]; simp
  have htsum : ∑' n : ℕ, a n * ((peso U V h n : ℝ) : ℂ) =
      ∑ n ∈ Finset.Ioc u v, a n * ((peso U V h n : ℝ) : ℂ) := tsum_eq_sum hpeso_out
  -- a função G
  obtain ⟨G, hG_def⟩ : ∃ G : ℂ → ℂ, G = fun s => Ez χ.primitiveCharacter z (s + (t : ℂ) * I) *
      Zf χ.primitiveCharacter (s + (t : ℂ) * I) := ⟨_, rfl⟩
  have hsh : ∀ s : ℂ, (s + (t : ℂ) * I).re = s.re := fun s => by simp
  have hGd : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re} := by
    rw [hG_def]
    have hadd : DifferentiableOn ℂ (fun s : ℂ => s + (t : ℂ) * I) {s : ℂ | 1 / 2 < s.re} :=
      (differentiableOn_id.add_const _)
    have h1 : DifferentiableOn ℂ (fun s : ℂ => Ez χ.primitiveCharacter z (s + (t : ℂ) * I))
        {s : ℂ | 1 / 2 < s.re} := by
      refine (differentiableOn_Ez χ.primitiveCharacter z).comp hadd (fun s hs => ?_)
      show 0 < (s + (t : ℂ) * I).re
      rw [hsh]
      have : 1 / 2 < s.re := hs
      linarith
    have h2 : DifferentiableOn ℂ (fun s : ℂ => Zf χ.primitiveCharacter (s + (t : ℂ) * I))
        {s : ℂ | 1 / 2 < s.re} := by
      refine (differentiableOn_Zf hG hχsP).comp hadd (fun s hs => ?_)
      show 1 / 2 < (s + (t : ℂ) * I).re
      rw [hsh]
      exact hs
    exact h1.mul h2
  have hGa : ∀ s : ℂ, 1 < s.re → G s = LSeries a s := by
    intro s hs
    have hs' : 1 < (s + (t : ℂ) * I).re := by rw [hsh]; exact hs
    simp only [hG_def]
    rw [← LSeries_nuZ_chi_Zf χ.primitiveCharacter z hs', ha_def]
    exact (LSeries_desloc _ t s).symm
  have hMb : ∀ s : ℂ, 1 - η ≤ s.re → s.re ≤ 2 → |s.im| ≤ T → ‖G s‖ ≤ Mf z η m Kc := by
    intro s hs1 hs2 hsT
    rw [hG_def]
    simp only [norm_mul]
    have hE : ‖Ez χ.primitiveCharacter z (s + (t : ℂ) * I)‖ ≤ (1 + Real.log z) ^ 26 := by
      refine (norm_Ez_le χ.primitiveCharacter z (by rw [hsh]; linarith)).trans ?_
      rw [hsh]
      exact prod_real_le hz hη hηz hs1 (by linarith)
    have hZ : ‖Zf χ.primitiveCharacter (s + (t : ℂ) * I)‖ ≤ |Kc| + Real.exp (M1f η * 8 ^ m) := by
      have e : s + (t : ℂ) * I = ((s.re : ℝ) : ℂ) + ((s.im + t : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [e]
      have hP0 : 0 < (χ.conductor : ℝ) * (T + |t| + 3) := by
        have h1 : (0 : ℝ) < χ.conductor := by
          exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne χ.conductor)
        have h2 := abs_nonneg t
        exact mul_pos h1 (by linarith)
      refine cota_Zf hG hKc hχsP hη hη1 hm (Y := T + |t|) ?_ hs1 hs2 ?_
      · refine le_trans (M3f_mono hη hP0 ?_) hM3
        have h2 := abs_nonneg t
        exact mul_le_mul_of_nonneg_right hqs_le (by linarith)
      · calc |s.im + t| ≤ |s.im| + |t| := abs_add_le _ _
          _ ≤ T + |t| := by linarith
    calc ‖Ez χ.primitiveCharacter z (s + (t : ℂ) * I)‖ * ‖Zf χ.primitiveCharacter (s + (t : ℂ) * I)‖
        ≤ (1 + Real.log z) ^ 26 * (|Kc| + Real.exp (M1f η * 8 ^ m)) :=
          mul_le_mul hE hZ (norm_nonneg _) (pow_nonneg (by linarith) _)
      _ ≤ Mf z η m Kc := by unfold Mf; linarith
  -- o deslocamento
  have hσ₀ : 1 / 2 < 1 - η := by linarith
  have hsuave := soma_suave_le ha1 (G := G) (σ₀ := 1 - η) (M := Mf z η m Kc) (T := T) hσ₀
    (by linarith) hGd hGa hMv2 hMb hT hU1 hh hUV
  rw [htsum] at hsuave
  have hb1 : ‖∑ n ∈ Finset.Ioc u v, a n * ((peso U V h n : ℝ) : ℂ)‖ ≤
      8 * Mf z η m Kc * (3 * D) ^ (2 - η) / h + 32 * Mf z η m Kc * (3 * D) ^ 3 / (h * T) := by
    refine hsuave.trans ?_
    have hp1 : V ^ (1 - η + 1) ≤ (3 * D) ^ (2 - η) := by
      rw [show 1 - η + 1 = 2 - η by ring]
      exact Real.rpow_le_rpow hV0.le hV3 (by linarith)
    have hp2 : V ^ 3 ≤ (3 * D) ^ 3 := pow_le_pow_left₀ hV0.le hV3 3
    have hT0 : 0 < h * T := mul_pos hh (by linarith)
    have a1 : 8 * Mf z η m Kc * V ^ (1 - η + 1) / h ≤ 8 * Mf z η m Kc * (3 * D) ^ (2 - η) / h :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 (by linarith)) hh.le
    have a2 : 32 * Mf z η m Kc * V ^ 3 / (h * T) ≤ 32 * Mf z η m Kc * (3 * D) ^ 3 / (h * T) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (by linarith)) hT0.le
    linarith
  -- as bordas
  have hedge : ‖∑ n ∈ Finset.Ioc u v, a n -
      ∑ n ∈ Finset.Ioc u v, a n * ((peso U V h n : ℝ) : ℂ)‖ ≤ 2 * h + 2 := by
    rw [← Finset.sum_sub_distrib]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊h⌋₊ + 1 := ⟨_, rfl⟩
    have hkh : (k : ℝ) ≤ h + 1 := by
      rw [hk]; push_cast; linarith [Nat.floor_le hh.le]
    have hkh' : h < (k : ℝ) := by
      rw [hk]; push_cast; exact Nat.lt_floor_add_one h
    have hsub : (Finset.Ioc u v).filter (fun n : ℕ => peso U V h n ≠ 1) ⊆
        Finset.Ioc u (u + k) ∪ Finset.Ioc (v - k) v := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Ioc] at hn
      obtain ⟨⟨hun, hnv⟩, hp⟩ := hn
      by_contra hc
      have hA : ¬ (u < n ∧ n ≤ u + k) := fun h' => hc (Finset.mem_union_left _
        (Finset.mem_Ioc.mpr h'))
      have hB : ¬ (v - k < n ∧ n ≤ v) := fun h' => hc (Finset.mem_union_right _
        (Finset.mem_Ioc.mpr h'))
      have h1 : u + k < n := by
        by_contra h'; exact hA ⟨hun, by omega⟩
      have h2 : n + k ≤ v := by
        by_contra h'; exact hB ⟨by omega, hnv⟩
      apply hp
      apply peso_meio hh hUV
      · have : ((u + k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast h1
        push_cast at this
        rw [hU]; linarith
      · have : ((n + k : ℕ) : ℝ) ≤ v := by exact_mod_cast h2
        push_cast at this
        rw [hV]; linarith
    calc ‖∑ n ∈ Finset.Ioc u v, (a n - a n * ((peso U V h n : ℝ) : ℂ))‖
        ≤ ∑ n ∈ Finset.Ioc u v, ‖a n - a n * ((peso U V h n : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc u v, (if peso U V h n ≠ 1 then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have e : a n - a n * ((peso U V h n : ℝ) : ℂ) = a n * ((1 - peso U V h n : ℝ) : ℂ) := by
            push_cast; ring
          rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          obtain ⟨p0, p1⟩ := peso_mem hh hUV n
          split_ifs with hp
          · calc ‖a n‖ * |1 - peso U V h n| ≤ 1 * 1 :=
                  mul_le_mul (ha1 n) (by rw [abs_of_nonneg (by linarith)]; linarith)
                    (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          · push Not at hp
            rw [hp]; simp
      _ = (((Finset.Ioc u v).filter (fun n : ℕ => peso U V h n ≠ 1)).card : ℝ) := by
          rw [Finset.sum_boole]
      _ ≤ ((Finset.Ioc u (u + k) ∪ Finset.Ioc (v - k) v).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((Finset.Ioc u (u + k)).card + (Finset.Ioc (v - k) v).card : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
      _ ≤ 2 * h + 2 := by
          rw [Nat.card_Ioc, Nat.card_Ioc, Nat.add_sub_cancel_left]
          have h3 : v - (v - k) ≤ k := by omega
          have h4 : ((v - (v - k) : ℕ) : ℝ) ≤ k := by exact_mod_cast h3
          linarith
  -- junta
  rw [hSa]
  have hsplit : ∑ n ∈ Finset.Ioc u v, a n =
      (∑ n ∈ Finset.Ioc u v, a n * ((peso U V h n : ℝ) : ℂ)) +
        (∑ n ∈ Finset.Ioc u v, a n - ∑ n ∈ Finset.Ioc u v, a n * ((peso U V h n : ℝ) : ℂ)) := by
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  linarith [hb1, hedge]

/-! ## 4. As contas finais -/

theorem pot_eta {L ζ : ℝ} (hL : 0 < L) (hζ : 0 < ζ) : (1 / L ^ (-ζ)) ^ (2 / ζ) = L ^ 2 := by
  rw [Real.rpow_neg hL.le, one_div, inv_inv, ← Real.rpow_mul hL.le,
    show ζ * (2 / ζ) = (2 : ℝ) by field_simp, Real.rpow_two]

theorem M3f_le_L2 {x ζ B C q t L : ℝ} (hx : 1 ≤ x) (hLdef : L = Real.log x) (hL1 : 1 ≤ L)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hη1 : L ^ (-ζ) ≤ 1 / 16)
    (hq1 : 1 ≤ q) (hqB : q ≤ L ^ B) (ht : |t| ≤ x ^ C) (hB : 0 < B) (hC : 0 < C)
    (hLc : 170 + (10 * B + 10 * C + 36) ≤ L) :
    M3f (L ^ (-ζ)) (q * (x ^ 3 + |t| + 3)) ≤ L ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hη0 : 0 < L ^ (-ζ) := Real.rpow_pos_of_pos hL0 _
  have hx0 : 0 < x := by linarith
  have hx3 : 0 < x ^ 3 := pow_pos hx0 3
  have hat := abs_nonneg t
  have hP1 : 1 ≤ q * (x ^ 3 + |t| + 3) := by nlinarith
  refine (M3f_le hη0 hη1 hP1).trans ?_
  have h1 : Real.log (1 + 1 / L ^ (-ζ)) ≤ L := by
    have e : 1 / L ^ (-ζ) = L ^ ζ := by rw [Real.rpow_neg hL0.le, one_div, inv_inv]
    rw [e]
    have hLζ : L ^ ζ ≤ L := by
      calc L ^ ζ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hζ1
        _ = L := Real.rpow_one L
    have hLζ0 : 0 < L ^ ζ := Real.rpow_pos_of_pos hL0 _
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + L ^ ζ by linarith)
    linarith
  have hB0 : 0 < L ^ B := Real.rpow_pos_of_pos hL0 _
  have hxC0 : 0 < x ^ (3 + C) := Real.rpow_pos_of_pos hx0 _
  have h2 : Real.log (3 * (q * (x ^ 3 + |t| + 3))) ≤ 14 + B * L + (3 + C) * L := by
    have hxC : x ^ 3 + |t| + 3 ≤ 5 * x ^ (3 + C) := by
      have a1 : x ^ 3 ≤ x ^ (3 + C) := by
        rw [show x ^ 3 = x ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
        exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)
      have a2 : x ^ C ≤ x ^ (3 + C) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      have a3 : 1 ≤ x ^ (3 + C) := Real.one_le_rpow hx (by linarith)
      linarith
    have hpos : 0 < x ^ 3 + |t| + 3 := by linarith
    calc Real.log (3 * (q * (x ^ 3 + |t| + 3)))
        ≤ Real.log (15 * (L ^ B * x ^ (3 + C))) := by
          apply Real.log_le_log (by positivity)
          have : q * (x ^ 3 + |t| + 3) ≤ L ^ B * (5 * x ^ (3 + C)) :=
            mul_le_mul hqB hxC hpos.le hB0.le
          linarith
      _ = Real.log 15 + B * Real.log L + (3 + C) * L := by
          rw [Real.log_mul (by norm_num) (mul_pos hB0 hxC0).ne',
            Real.log_mul hB0.ne' hxC0.ne', Real.log_rpow hL0, Real.log_rpow hx0, ← hLdef]
          ring
      _ ≤ 14 + B * L + (3 + C) * L := by
          have a1 : Real.log 15 ≤ 14 := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 15 by norm_num); linarith
          have a2 : Real.log L ≤ L := by
            have := Real.log_le_sub_one_of_pos hL0; linarith
          nlinarith [mul_le_mul_of_nonneg_left a2 hB.le]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  nlinarith [mul_le_mul_of_nonneg_left hLc hL0.le]

theorem Mf_le {L ζ m Kc : ℝ} (hL : 1 ≤ L) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hm : 0 ≤ m) :
    Mf (Real.exp (L ^ ζ)) (L ^ (-ζ)) m Kc ≤
      (2 ^ 26 * (|Kc| + Real.exp (2 * Real.pi * (8 : ℝ) ^ m) * 5 ^ (3 * (8 : ℝ) ^ m)) + 2) *
        L ^ (26 + 3 * (8 : ℝ) ^ m) := by
  have hL0 : 0 < L := by linarith
  have hK : 0 ≤ (8 : ℝ) ^ m := Real.rpow_nonneg (by norm_num) _
  have hLζ0 : 0 < L ^ ζ := Real.rpow_pos_of_pos hL0 _
  have hLζ : L ^ ζ ≤ L := by
    calc L ^ ζ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hζ1
      _ = L := Real.rpow_one L
  have hM1 : M1f (L ^ (-ζ)) ≤ 3 * Real.log (5 * L) + 2 * Real.pi := by
    rw [M1f_eq (Real.rpow_pos_of_pos hL0 _)]
    have e1 : 4 / L ^ (-ζ) = 4 * L ^ ζ := by rw [Real.rpow_neg hL0.le, div_inv_eq_mul]
    have e2 : 1 / L ^ (-ζ) = L ^ ζ := by rw [Real.rpow_neg hL0.le, one_div, inv_inv]
    rw [e1, e2]
    have a1 : Real.log (1 + 4 * L ^ ζ) ≤ Real.log (5 * L) :=
      Real.log_le_log (by linarith) (by linarith)
    have a2 : Real.log (1 + L ^ ζ) ≤ Real.log (5 * L) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  have h5L : 0 < 5 * L := by linarith
  have hexp : Real.exp (M1f (L ^ (-ζ)) * (8 : ℝ) ^ m) ≤
      Real.exp (2 * Real.pi * (8 : ℝ) ^ m) * 5 ^ (3 * (8 : ℝ) ^ m) * L ^ (3 * (8 : ℝ) ^ m) := by
    calc Real.exp (M1f (L ^ (-ζ)) * (8 : ℝ) ^ m)
        ≤ Real.exp ((3 * Real.log (5 * L) + 2 * Real.pi) * (8 : ℝ) ^ m) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hM1 hK)
      _ = Real.exp (2 * Real.pi * (8 : ℝ) ^ m) * Real.exp (Real.log (5 * L) * (3 * (8 : ℝ) ^ m)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp (2 * Real.pi * (8 : ℝ) ^ m) * (5 * L) ^ (3 * (8 : ℝ) ^ m) := by
          rw [← Real.rpow_def_of_pos h5L]
      _ = Real.exp (2 * Real.pi * (8 : ℝ) ^ m) * 5 ^ (3 * (8 : ℝ) ^ m) * L ^ (3 * (8 : ℝ) ^ m) := by
          rw [Real.mul_rpow (by norm_num) hL0.le]; ring
  have h26 : (1 + Real.log (Real.exp (L ^ ζ))) ^ 26 ≤ 2 ^ 26 * L ^ (26 : ℝ) := by
    rw [Real.log_exp, show (26 : ℝ) = ((26 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 26
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = L ^ (26 + 3 * (8 : ℝ) ^ m) := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by rw [hY]; exact Real.one_le_rpow hL (by linarith)
  have hY26 : L ^ (26 : ℝ) ≤ Y := by
    rw [hY]; exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hYprod : L ^ (26 : ℝ) * L ^ (3 * (8 : ℝ) ^ m) = Y := by rw [hY, ← Real.rpow_add hL0]
  rw [← hY]
  unfold Mf
  have hc5 : 0 ≤ Real.exp (2 * Real.pi * (8 : ℝ) ^ m) * 5 ^ (3 * (8 : ℝ) ^ m) :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by norm_num) _)
  have hL26 : 0 ≤ L ^ (26 : ℝ) := Real.rpow_nonneg hL0.le _
  have hL3K : 0 ≤ L ^ (3 * (8 : ℝ) ^ m) := Real.rpow_nonneg hL0.le _
  have hpow0 : 0 ≤ (1 + Real.log (Real.exp (L ^ ζ))) ^ 26 := by
    rw [Real.log_exp]; exact pow_nonneg (by linarith) _
  have hsum0 : 0 ≤ |Kc| + Real.exp (M1f (L ^ (-ζ)) * (8 : ℝ) ^ m) :=
    add_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have step1 : (1 + Real.log (Real.exp (L ^ ζ))) ^ 26 * (|Kc| + Real.exp (M1f (L ^ (-ζ)) * (8 : ℝ) ^ m))
      ≤ (2 ^ 26 * L ^ (26 : ℝ)) *
        (|Kc| + Real.exp (2 * Real.pi * (8 : ℝ) ^ m) * 5 ^ (3 * (8 : ℝ) ^ m) * L ^ (3 * (8 : ℝ) ^ m)) :=
    mul_le_mul h26 (by linarith) hsum0 (mul_nonneg (by norm_num) hL26)
  have e3 : (2 ^ 26 * L ^ (26 : ℝ)) *
      (|Kc| + Real.exp (2 * Real.pi * (8 : ℝ) ^ m) * 5 ^ (3 * (8 : ℝ) ^ m) * L ^ (3 * (8 : ℝ) ^ m)) =
      2 ^ 26 * |Kc| * L ^ (26 : ℝ) +
        2 ^ 26 * (Real.exp (2 * Real.pi * (8 : ℝ) ^ m) * 5 ^ (3 * (8 : ℝ) ^ m)) *
          (L ^ (26 : ℝ) * L ^ (3 * (8 : ℝ) ^ m)) := by ring
  rw [e3, hYprod] at step1
  have h4 : 2 ^ 26 * |Kc| * L ^ (26 : ℝ) ≤ 2 ^ 26 * |Kc| * Y :=
    mul_le_mul_of_nonneg_left hY26 (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hY1 (show (0 : ℝ) ≤ 2 by norm_num)]

theorem pot_tres_D {D η : ℝ} (hD : 1 ≤ D) (hη : 0 ≤ η) :
    (3 * D) ^ (2 - η) ≤ 9 * D ^ 2 * D ^ (-η) := by
  have hD0 : 0 < D := by linarith
  rw [Real.mul_rpow (by norm_num) hD0.le]
  have h3 : (3 : ℝ) ^ (2 - η) ≤ 9 := by
    calc (3 : ℝ) ^ (2 - η) ≤ (3 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 9 := by rw [Real.rpow_two]; norm_num
  have hDsplit : D ^ (2 - η) = D ^ 2 * D ^ (-η) := by
    rw [show 2 - η = (2 : ℝ) + (-η) by ring, Real.rpow_add hD0, Real.rpow_two]
  rw [hDsplit]
  have h0 : 0 ≤ D ^ 2 * D ^ (-η) := mul_nonneg (sq_nonneg D) (Real.rpow_nonneg hD0.le _)
  have := mul_le_mul_of_nonneg_right h3 h0
  linarith

theorem D_pot_neg {x D δ ζ : ℝ} (hx : 1 ≤ x) (hD : x ^ δ ≤ D) (hL : 0 < Real.log x) :
    D ^ (-(Real.log x) ^ (-ζ)) ≤ Real.exp (-(δ * (Real.log x) ^ (1 - ζ))) := by
  have hx0 : 0 < x := by linarith
  have hD0 : 0 < D := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 δ) hD
  rw [Real.rpow_def_of_pos hD0]
  apply Real.exp_le_exp.mpr
  have h1 : δ * Real.log x ≤ Real.log D := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hx0 δ) hD
    rwa [Real.log_rpow hx0] at this
  have h2 : (Real.log x) ^ (1 - ζ) = Real.log x * (Real.log x) ^ (-ζ) := by
    rw [show 1 - ζ = 1 + (-ζ) by ring, Real.rpow_add hL, Real.rpow_one]
  have h3 : 0 < (Real.log x) ^ (-ζ) := Real.rpow_pos_of_pos hL _
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_right h1 h3.le]

theorem num_a {Mv D X E Dη P1 : ℝ} (hMv : 0 ≤ Mv) (hD : 0 < D) (hX : 0 < X) (hDη0 : 0 ≤ Dη)
    (hP1 : P1 ≤ 9 * D ^ 2 * Dη) (hDη : Dη ≤ E) (hF1 : 72 * Mv * X ^ 2 * E ≤ 1) :
    8 * Mv * P1 / (D / X) ≤ D / X := by
  rw [div_div_eq_mul_div, div_le_div_iff₀ hD hX]
  have h1 : 8 * Mv * P1 ≤ 8 * Mv * (9 * D ^ 2 * Dη) :=
    mul_le_mul_of_nonneg_left hP1 (by linarith)
  have hk : 0 ≤ 72 * Mv * X ^ 2 := mul_nonneg (by linarith) (sq_nonneg X)
  have h3 : 72 * Mv * X ^ 2 * Dη ≤ 72 * Mv * X ^ 2 * E := mul_le_mul_of_nonneg_left hDη hk
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg X), mul_le_mul_of_nonneg_right h3 (sq_nonneg D),
    mul_le_mul_of_nonneg_right hF1 (sq_nonneg D)]

theorem num_b {Mv D X x : ℝ} (hMv : 0 ≤ Mv) (hD1 : 1 ≤ D) (hX : 0 < X) (hx : 1 ≤ x)
    (hDx : D ≤ 3 * x) (hF2 : 7776 * Mv * X ^ 2 ≤ x) :
    32 * Mv * (3 * D) ^ 3 / (D / X * x ^ 3) ≤ D / X := by
  have hD : 0 < D := by linarith
  have hx0 : 0 < x := by linarith
  rw [show D / X * x ^ 3 = D * x ^ 3 / X by ring, div_div_eq_mul_div,
    div_le_div_iff₀ (by positivity) hX]
  -- 864·Mv·D·X² ≤ x³
  have hk : 0 ≤ 864 * Mv * X ^ 2 := mul_nonneg (by linarith) (sq_nonneg X)
  have a1 : 864 * Mv * X ^ 2 * D ≤ 864 * Mv * X ^ 2 * (3 * x) := mul_le_mul_of_nonneg_left hDx hk
  have a2 : 864 * Mv * X ^ 2 * (3 * x) ≤ x * x := by nlinarith
  have a3 : x * x ≤ x ^ 3 := by nlinarith
  have a4 : 864 * Mv * X ^ 2 * D ≤ x ^ 3 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left a4 (sq_nonneg D)]

/-! ## 5. GRH ⟹ Prop81 -/

/-- **GRH ⟹ Proposição 8.1 de Lichtman** (0 < ζ < 1). -/
theorem prop81_de_GRH {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) (hG : GRH) : Prop81 ζ := by
  intro δ B C A hδ hB hC hA
  obtain ⟨Kc, hKc⟩ := Zf_compacto hG
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = 2 / ζ := ⟨_, rfl⟩
  have hm : 0 ≤ m := by rw [hm_def]; exact div_nonneg (by norm_num) hζ.le
  obtain ⟨cM, hcM⟩ : ∃ cM : ℝ,
      cM = 2 ^ 26 * (|Kc| + Real.exp (2 * Real.pi * (8 : ℝ) ^ m) * 5 ^ (3 * (8 : ℝ) ^ m)) + 2 := ⟨_, rfl⟩
  obtain ⟨kM, hkM⟩ : ∃ kM : ℝ, kM = 26 + 3 * (8 : ℝ) ^ m := ⟨_, rfl⟩
  have e1 : ∀ᶠ L : ℝ in atTop, 1 ≤ L := eventually_ge_atTop 1
  have e2 : ∀ᶠ L : ℝ in atTop, 16 ≤ L ^ ζ := (tendsto_rpow_atTop hζ).eventually_ge_atTop 16
  have e3 := pot_le_exp hζ one_pos 1 B
  have e4 : ∀ᶠ L : ℝ in atTop, 170 + (10 * B + 10 * C + 36) ≤ L := eventually_ge_atTop _
  have e5 := pot_le_exp (show 0 < 1 - ζ by linarith) hδ (72 * cM) (kM + 2 * A)
  have e6 := pot_le_exp one_pos one_pos (7776 * cM) (kM + 2 * A)
  have e7 := pot_le_exp one_pos hδ 2 A
  have ex := Real.tendsto_log_atTop.eventually
    (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and e7))))))
  have ex2 : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ δ := (tendsto_rpow_atTop hδ).eventually_ge_atTop 2
  have ex3 : ∀ᶠ x : ℝ in atTop, 1 ≤ x := eventually_ge_atTop 1
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (ex.and (ex2.and ex3))
  refine ⟨5, x₀, by norm_num, fun x hx D hD1 hD2 u v hI q hq hqB χ t ht => ?_⟩
  obtain ⟨⟨hL1, hL16, hLB, hLc, hL5, hL6, hL7⟩, hxδ, hx1⟩ := hx₀ x hx
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log x := ⟨_, rfl⟩
  rw [← hL] at hL1 hL16 hLB hLc hL5 hL6 hL7 hqB
  rw [← hL]
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  simp only [one_mul, Real.rpow_one] at hLB hL6 hL7
  -- η, z, X, h
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = L ^ (-ζ) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact Real.rpow_pos_of_pos hL0 _
  have hη16 : η ≤ 1 / 16 := by
    rw [hη, Real.rpow_neg hL0.le, one_div]
    exact inv_anti₀ (by norm_num) hL16
  have hz : CotaDoVazamento.zz ζ x = Real.exp (L ^ ζ) := by unfold CotaDoVazamento.zz; rw [hL]
  have hlogz : Real.log (CotaDoVazamento.zz ζ x) = L ^ ζ := by rw [hz, Real.log_exp]
  have hz3 : 3 ≤ CotaDoVazamento.zz ζ x := by
    rw [hz]
    have := Real.add_one_le_exp (L ^ ζ)
    linarith
  have hηz : η * Real.log (CotaDoVazamento.zz ζ x) ≤ 1 := by
    rw [hlogz, hη, Real.rpow_neg hL0.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hL0 _).ne']
  have hqz : (q : ℝ) ≤ CotaDoVazamento.zz ζ x := by rw [hz]; linarith
  have hD2' : 2 ≤ D := le_trans hxδ hD1
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = L ^ A := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; exact Real.rpow_pos_of_pos hL0 _
  have hh0 : 0 < D / X := div_pos (by linarith) hX0
  have hT1 : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ hx1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hM3 : M3f η (q * (x ^ 3 + |t| + 3)) ≤ (1 / η) ^ m := by
    have e : (1 / η) ^ m = L ^ 2 := by rw [hη, hm_def]; exact pot_eta hL0 hζ
    rw [e, hη]
    exact M3f_le_L2 hx1 hL hL1 hζ hζ1.le (by rw [← hη]; exact hη16) hq1 hqB ht hB hC hLc
  -- a cota para parâmetros fixos
  have hcore := soma_aspera_le hG hKc χ t hq hqz hz3 hη0 hη16 hηz hm hM3 hT1 hh0 hD2' hI
  -- Mf ≤ cM L^kM
  have hMv : Mf (CotaDoVazamento.zz ζ x) η m Kc ≤ cM * L ^ kM := by
    rw [hz, hη, hcM, hkM]
    exact Mf_le hL1 hζ hζ1.le hm
  have hMv0 : 0 ≤ Mf (CotaDoVazamento.zz ζ x) η m Kc := by
    unfold Mf
    have : 0 ≤ (1 + Real.log (CotaDoVazamento.zz ζ x)) ^ 26 * (|Kc| + Real.exp (M1f η * 8 ^ m)) :=
      mul_nonneg (pow_nonneg (by rw [hlogz]; linarith [Real.rpow_pos_of_pos hL0 ζ]) _)
        (add_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    linarith
  have hX2 : X ^ 2 = L ^ (2 * A) := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; ring_nf
  have hLkA : 0 ≤ L ^ (2 * A) := Real.rpow_nonneg hL0.le _
  have hprod : L ^ kM * L ^ (2 * A) = L ^ (kM + 2 * A) := by rw [← Real.rpow_add hL0]
  -- F1
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-(δ * L ^ (1 - ζ))) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hF1 : 72 * Mf (CotaDoVazamento.zz ζ x) η m Kc * X ^ 2 * E ≤ 1 := by
    rw [hX2]
    calc 72 * Mf (CotaDoVazamento.zz ζ x) η m Kc * L ^ (2 * A) * E ≤ 72 * (cM * L ^ kM) * L ^ (2 * A) * E :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hMv (by norm_num)) hLkA) hE0.le
      _ = 72 * cM * (L ^ kM * L ^ (2 * A)) * E := by ring
      _ = 72 * cM * L ^ (kM + 2 * A) * E := by rw [hprod]
      _ ≤ Real.exp (δ * L ^ (1 - ζ)) * E := mul_le_mul_of_nonneg_right hL5 hE0.le
      _ = 1 := by rw [hE, ← Real.exp_add]; simp
  -- F2
  have hF2 : 7776 * Mf (CotaDoVazamento.zz ζ x) η m Kc * X ^ 2 ≤ x := by
    rw [hX2]
    calc 7776 * Mf (CotaDoVazamento.zz ζ x) η m Kc * L ^ (2 * A) ≤ 7776 * (cM * L ^ kM) * L ^ (2 * A) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMv (by norm_num)) hLkA
      _ = 7776 * cM * (L ^ kM * L ^ (2 * A)) := by ring
      _ = 7776 * cM * L ^ (kM + 2 * A) := by rw [hprod]
      _ ≤ Real.exp L := hL6
      _ = x := by rw [hL, Real.exp_log hx0]
  -- F3
  have hF3 : 2 * X ≤ D := by
    rw [hX]
    refine le_trans hL7 (le_trans ?_ hD1)
    rw [Real.rpow_def_of_pos hx0, ← hL, mul_comm]
  -- as três parcelas
  have hDη : D ^ (-η) ≤ E := by
    rw [hη, hE, hL]
    exact D_pot_neg hx1 hD1 (by rw [← hL]; exact hL0)
  have hpa := num_a hMv0 (by linarith) hX0 (Real.rpow_nonneg (by linarith) _)
    (pot_tres_D (by linarith) hη0.le) hDη hF1
  have hpb := num_b (x := x) hMv0 (by linarith) hX0 hx1 hD2 hF2
  have hpc : 2 * (D / X) + 2 ≤ 3 * (D / X) := by
    have : 2 ≤ D / X := by rw [le_div_iff₀ hX0]; linarith
    linarith
  have htarget : 5 * D * L ^ (-A) = 5 * (D / X) := by
    rw [hX, Real.rpow_neg hL0.le]; ring
  rw [htarget]
  linarith [hcore, hpa, hpb, hpc]

/-! ## 6. A sub-etapa 1.2 com GRH no lugar de Prop81 -/

section Corolarios

open MostradoresEHLonga CotaDoVazamento

local notation "Λ" => ArithmeticFunction.vonMangoldt

theorem maiores_de_GRH {α β ζ : ℝ} (hα : 0 < α) (hβ1 : β < 1) (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (hG : GRH) : MaioresArcos α β ζ eta0 :=
  maiores_de_prop81 hα hβ1 hζ (prop81_de_GRH hζ hζ1 hG)

theorem bilinear_de_GRH {α β ζ : ℝ} (hα : 0 < α) (hβ1 : β < 1) (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (hG : GRH) (hmin : MenoresReduzida α β ζ eta0) : BilinearLichtman α β ζ :=
  bilinear_de_prop81 hα hβ1 hζ (prop81_de_GRH hζ hζ1 hG) hmin

theorem gemeos_de_GRH {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c) (hG : GRH)
    (hmin : MenoresReduzida (c + (1 / 6 - c) / 2) (1 / 2 - (1 / 6 - c) / 2) (3 / 4) eta0)
    (hBV : BVMoebius) :
    ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ (p + 2).Prime :=
  gemeos_de_prop81 hc hc6 hEH (prop81_de_GRH (by norm_num) (by norm_num) hG) hmin hBV

theorem assintotica_de_GRH {c : ℝ} (hc : 0 < c) (hc6 : c < 1 / 6) (hEH : EHLonga c) (hG : GRH)
    (hmin : MenoresReduzida (c + (1 / 6 - c) / 2) (1 / 2 - (1 / 6 - c) / 2) (3 / 4) eta0)
    (hBV : BVMoebius) (η' : ℝ) (hη' : 0 < η') :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * Λ (n + 2) - SS * N| ≤ η' * N :=
  assintotica_de_prop81 hc hc6 hEH (prop81_de_GRH (by norm_num) (by norm_num) hG) hmin hBV η' hη'

end Corolarios

end H1Lichtman

#print axioms H1Lichtman.soma_aspera_le
#print axioms H1Lichtman.prop81_de_GRH
#print axioms H1Lichtman.maiores_de_GRH
#print axioms H1Lichtman.bilinear_de_GRH
#print axioms H1Lichtman.gemeos_de_GRH
#print axioms H1Lichtman.assintotica_de_GRH
