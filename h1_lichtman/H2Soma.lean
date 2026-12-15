/-
# Etapa 2: a soma áspera sem GRH, com a entrada analítica no retângulo   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "contine com a etapa 2" (rota de Vinogradov–Korobov). O teorema
  `soma_aspera_le` (H1GRHProp81) usava a GRH em dois lugares: a holomorfia de Zf = 1/L em
  Re s > 1/2 e a cota de Zf perto de Re s = 1. Aqui as duas entram como hipótese só no retângulo
  deslocado do contorno.

DEFINIÇÕES
  Mr z Kz = (1 + log z)^{26}·|Kz| + 2   (cota de |E_z·Zf| no retângulo quando |Zf| ≤ Kz).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `differentiableOn_Zf_um` : Zf χ é holomorfa em Re s > 1, sem hipótese (lá Zf χ é a série de
                               Dirichlet de χμ, de abscissa de convergência absoluta ≤ 1).
  * `soma_aspera_le_ret`     : se, para todo caráter primitivo ψ de módulo q' ≤ q, Zf ψ é holomorfa
                               no retângulo [1 − η, 2] × [t − T, t + T] e |Zf ψ| ≤ Kz lá, e
                               1 ≤ q ≤ z, z ≥ 3, 0 < η ≤ 1/16, η·log z ≤ 1, T ≥ 1, h > 0, D ≥ 2,
                               todo d ∈ (u, v] em [D, 2D], então
                               |Σ_{d∈(u,v]} μ(d)R_z(d)χ(d)d^{−it}|
                                 ≤ 8·Mr·(3D)^{2−η}/h + 32·Mr·(3D)³/(hT) + 2h + 2.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados. A hipótese sobre Zf ψ no retângulo é a entrada
    analítica; a GRH a implica, e a etapa 2 a deduz da região de Vinogradov–Korobov.

DE ONDE VÊM AS HIPÓTESES
  * a entrada analítica no retângulo: ver H2Entrada (`EntradaZf`).
-/
import H2Ret
import H1GRHProp81
import Mathlib.Tactic

open Complex Filter
open scoped Real

namespace H1Lichtman

/-- `Zf χ` é holomorfa em Re s > 1, sem hipótese: lá ela é a série de Dirichlet de χμ. -/
theorem differentiableOn_Zf_um {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    DifferentiableOn ℂ (Zf χ) {s : ℂ | 1 < s.re} := by
  have hab : LSeries.abscissaOfAbsConv (fun n => χ n * (ArithmeticFunction.moebius n : ℂ)) ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => ?_⟩
    have hmu : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    calc ‖χ n * (ArithmeticFunction.moebius n : ℂ)‖
        = ‖χ n‖ * ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ := norm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul (DirichletCharacter.norm_le_one χ _)
          (by rw [Complex.norm_intCast]; exact hmu) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hd := LSeries_differentiableOn (fun n => χ n * (ArithmeticFunction.moebius n : ℂ))
  refine (hd.mono fun s hs => ?_).congr fun s hs => Zf_eq_LSeries χ hs
  have h1 : (1 : ℝ) < s.re := hs
  exact lt_of_le_of_lt hab (by exact_mod_cast h1)

/-- A constante da cota de |E_z·Zf| no retângulo, com |Zf| ≤ Kz. -/
noncomputable def Mr (z Kz : ℝ) : ℝ := (1 + Real.log z) ^ 26 * |Kz| + 2

theorem soma_aspera_le_ret {Kz : ℝ}
    {z η T h D : ℝ} {u v q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hZ : ∀ (q' : ℕ) [NeZero q'] (ψ : DirichletCharacter ℂ q'), ψ.IsPrimitive → q' ≤ q →
      DifferentiableOn ℂ (Zf ψ) (Set.uIcc (1 - η) 2 ×ℂ Set.uIcc (t - T) (t + T)) ∧
      ∀ s : ℂ, 1 - η ≤ s.re → s.re ≤ 2 → |s.im - t| ≤ T → ‖Zf ψ s‖ ≤ Kz)
    (hq : 1 ≤ q) (hqz : (q : ℝ) ≤ z) (hz : 3 ≤ z) (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (hηz : η * Real.log z ≤ 1)
    (hT : 1 ≤ T) (hh : 0 < h) (hD : 2 ≤ D)
    (hI : ∀ d ∈ Finset.Ioc u v, D ≤ d ∧ (d : ℝ) ≤ 2 * D) :
    ‖∑ d ∈ Finset.Ioc u v, ((CotaDoVazamento.nuZ z d : ℝ) : ℂ) * χ (d : ZMod q) * en d t‖ ≤
      8 * Mr z Kz * (3 * D) ^ (2 - η) / h + 32 * Mr z Kz * (3 * D) ^ 3 / (h * T) +
        (2 * h + 2) := by
  haveI : NeZero q := ⟨by omega⟩
  have hlogz : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
  have hMv2 : 2 ≤ Mr z Kz := by
    unfold Mr
    have : 0 ≤ (1 + Real.log z) ^ 26 * |Kz| :=
      mul_nonneg (pow_nonneg (by linarith) _) (abs_nonneg _)
    linarith
  have hD0 : 0 < D := by linarith
  have hR1 : 0 ≤ 8 * Mr z Kz * (3 * D) ^ (2 - η) / h :=
    div_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)) hh.le
  have hR2 : 0 ≤ 32 * Mr z Kz * (3 * D) ^ 3 / (h * T) :=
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
  have hqs_le' : χ.conductor ≤ q := Nat.le_of_dvd (by omega) (DirichletCharacter.conductor_dvd_level χ)
  obtain ⟨hZd, hZb⟩ := hZ χ.conductor χ.primitiveCharacter hχsP hqs_le'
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
  have hGd1 : DifferentiableOn ℂ G {s : ℂ | 1 < s.re} := by
    rw [hG_def]
    have hadd : DifferentiableOn ℂ (fun s : ℂ => s + (t : ℂ) * I) {s : ℂ | 1 < s.re} :=
      (differentiableOn_id.add_const _)
    have h1 : DifferentiableOn ℂ (fun s : ℂ => Ez χ.primitiveCharacter z (s + (t : ℂ) * I))
        {s : ℂ | 1 < s.re} := by
      refine (differentiableOn_Ez χ.primitiveCharacter z).comp hadd (fun s hs => ?_)
      show 0 < (s + (t : ℂ) * I).re
      rw [hsh]
      have : 1 < s.re := hs
      linarith
    have h2 : DifferentiableOn ℂ (fun s : ℂ => Zf χ.primitiveCharacter (s + (t : ℂ) * I))
        {s : ℂ | 1 < s.re} := by
      refine (differentiableOn_Zf_um χ.primitiveCharacter).comp hadd (fun s hs => ?_)
      show 1 < (s + (t : ℂ) * I).re
      rw [hsh]
      exact hs
    exact h1.mul h2
  have hGr : DifferentiableOn ℂ G (Set.uIcc (1 - η) 2 ×ℂ Set.uIcc (-T) T) := by
    rw [hG_def]
    have hadd : DifferentiableOn ℂ (fun s : ℂ => s + (t : ℂ) * I)
        (Set.uIcc (1 - η) 2 ×ℂ Set.uIcc (-T) T) := (differentiableOn_id.add_const _)
    have h1 : DifferentiableOn ℂ (fun s : ℂ => Ez χ.primitiveCharacter z (s + (t : ℂ) * I))
        (Set.uIcc (1 - η) 2 ×ℂ Set.uIcc (-T) T) := by
      refine (differentiableOn_Ez χ.primitiveCharacter z).comp hadd (fun s hs => ?_)
      show 0 < (s + (t : ℂ) * I).re
      rw [hsh]
      rw [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith : 1 - η ≤ 2)] at hs
      linarith [hs.1.1]
    have h2 : DifferentiableOn ℂ (fun s : ℂ => Zf χ.primitiveCharacter (s + (t : ℂ) * I))
        (Set.uIcc (1 - η) 2 ×ℂ Set.uIcc (-T) T) := by
      refine hZd.comp hadd (fun s hs => ?_)
      rw [Complex.mem_reProdIm] at hs ⊢
      refine ⟨by rw [hsh]; exact hs.1, ?_⟩
      have him : (s + (t : ℂ) * I).im = s.im + t := by simp
      rw [him]
      have hs2 := hs.2
      rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at hs2
      rw [Set.uIcc_of_le (by linarith : t - T ≤ t + T)]
      exact ⟨by linarith [hs2.1], by linarith [hs2.2]⟩
    exact h1.mul h2
  have hGa : ∀ s : ℂ, 1 < s.re → G s = LSeries a s := by
    intro s hs
    have hs' : 1 < (s + (t : ℂ) * I).re := by rw [hsh]; exact hs
    simp only [hG_def]
    rw [← LSeries_nuZ_chi_Zf χ.primitiveCharacter z hs', ha_def]
    exact (LSeries_desloc _ t s).symm
  have hMb : ∀ s : ℂ, 1 - η ≤ s.re → s.re ≤ 2 → |s.im| ≤ T → ‖G s‖ ≤ Mr z Kz := by
    intro s hs1 hs2 hsT
    rw [hG_def]
    simp only [norm_mul]
    have hE : ‖Ez χ.primitiveCharacter z (s + (t : ℂ) * I)‖ ≤ (1 + Real.log z) ^ 26 := by
      refine (norm_Ez_le χ.primitiveCharacter z (by rw [hsh]; linarith)).trans ?_
      rw [hsh]
      exact prod_real_le hz hη hηz hs1 (by linarith)
    have hZ' : ‖Zf χ.primitiveCharacter (s + (t : ℂ) * I)‖ ≤ Kz := by
      refine hZb _ (by rw [hsh]; exact hs1) (by rw [hsh]; exact hs2) ?_
      have him : (s + (t : ℂ) * I).im = s.im + t := by simp
      rw [him, show s.im + t - t = s.im by ring]
      exact hsT
    calc ‖Ez χ.primitiveCharacter z (s + (t : ℂ) * I)‖ * ‖Zf χ.primitiveCharacter (s + (t : ℂ) * I)‖
        ≤ (1 + Real.log z) ^ 26 * |Kz| :=
          mul_le_mul hE (hZ'.trans (le_abs_self Kz)) (norm_nonneg _) (pow_nonneg (by linarith) _)
      _ ≤ Mr z Kz := by unfold Mr; linarith
  -- o deslocamento
  have hσ₀ : 1 / 2 < 1 - η := by linarith
  have hsuave := soma_suave_le_ret ha1 (G := G) (σ₀ := 1 - η) (M := Mr z Kz) (T := T) hσ₀
    (by linarith) hGd1 hGr hGa hMv2 hMb hT hU1 hh hUV
  rw [htsum] at hsuave
  have hb1 : ‖∑ n ∈ Finset.Ioc u v, a n * ((peso U V h n : ℝ) : ℂ)‖ ≤
      8 * Mr z Kz * (3 * D) ^ (2 - η) / h + 32 * Mr z Kz * (3 * D) ^ 3 / (h * T) := by
    refine hsuave.trans ?_
    have hp1 : V ^ (1 - η + 1) ≤ (3 * D) ^ (2 - η) := by
      rw [show 1 - η + 1 = 2 - η by ring]
      exact Real.rpow_le_rpow hV0.le hV3 (by linarith)
    have hp2 : V ^ 3 ≤ (3 * D) ^ 3 := pow_le_pow_left₀ hV0.le hV3 3
    have hT0 : 0 < h * T := mul_pos hh (by linarith)
    have a1 : 8 * Mr z Kz * V ^ (1 - η + 1) / h ≤ 8 * Mr z Kz * (3 * D) ^ (2 - η) / h :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 (by linarith)) hh.le
    have a2 : 32 * Mr z Kz * V ^ 3 / (h * T) ≤ 32 * Mr z Kz * (3 * D) ^ 3 / (h * T) :=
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

end H1Lichtman

#print axioms H1Lichtman.differentiableOn_Zf_um
#print axioms H1Lichtman.soma_aspera_le_ret
