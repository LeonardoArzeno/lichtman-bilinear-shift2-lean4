/-
# O Lema 9.4 de Lichtman (forma explícita): o teorema final   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3". Monta, a partir de H13Lema94, a forma explícita do Lema 9.4
  de Lichtman (arXiv 2611.28392, (9.20) e (10.8)) numa escala D: κ·|⟨f, Tf⟩ − ⟨f, Af⟩| pequeno, com
  A = GTG e G o indicador de `bomL` (os testes (9.15)–(9.16)).

DEFINIÇÕES
  κ = V^{−(nA+1)}, A = D·Y·M, W = ⌈18·D·Y⌉;
  K₁ = 33·15·(6/π²)·A·N·εb,  K₂ = (2W+17)·C·A·N·Sb⁵·min(A,N)^{−θ}·Nb.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `troca4` : troca de ordem de somas (álgebra).
  * `num_nonneg` : num1 t + num2 t ≥ 0.
  * `nucleo_v_le` : Σ_{s'} ‖T((v,t), s')‖ ≤ (nA+1)^{−k}·Σ_l (1/V)·Σ_{g compatível} Σ_k ‖H^min‖·#{w₁}.
  * `t_le` : Σ_{v ruim} Σ_{s'} ‖T((v,t), s')‖ ≤ Hs·(K₁/c + K₂·#𝒜/V)   (c = ∏t).
  * `lema94` : com `Cor101 C θ` (C ≥ 0) e as cotas uniformes len1 + len2 ≤ εb, num1 + num2 ≤ Nb,
        c·a_g ≤ Sb, Σ_k ‖H^min(k; a_g, b)‖ ≤ Hs (εb, Nb, Sb, Hs ≥ 0):
        κ·‖Pair D − PairA bomL D‖ ≤ 2Bb²·Hs·(K₁ + K₂·κ·#Tup·#𝒜/V).

HIPÓTESES (não provadas aqui)
  * `Cor101 C θ` : a Corolário 10.1 de Lichtman (hipótese própria; H13Cor101).
  * tamanho: `Dados.Hip`, `HipSup`, V_i > 0, D > 0, A ≥ 2, N ≥ 2, Y^{−7/10} < 1, 100e^{−λ} < 1.

DE ONDE VÊM AS HIPÓTESES
  * `Cor101`: Lema A.1 de Lü–Wang–Wu (arXiv 2610.20242, Apêndice A), somado sobre as classes de
    SL₂(Z/SZ) com as retas prescritas (Lichtman, prova da Cor. 10.1).
  * tamanho: Lichtman (3.1), (6.1)–(6.2), (9.5)–(9.7).
-/
import H13Lema94
import Mathlib.Tactic

open Finset

open scoped InnerProductSpace

namespace H1Lichtman

open CotaDoVazamento

theorem troca4 {α β γ δ : Type*} (s : Finset α) (L : Finset β) (G : Finset γ) (Kf : Finset δ)
    (a : α → ℝ) (F : β → γ → δ → α → ℝ) (c₀ e : ℝ) :
    ∑ v ∈ s, a v * (c₀ * ∑ l ∈ L, e * ∑ g ∈ G, ∑ k ∈ Kf, F l g k v)
      = c₀ * ∑ l ∈ L, e * ∑ g ∈ G, ∑ k ∈ Kf, ∑ v ∈ s, a v * F l g k v := by
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

namespace DadosOp

variable {O : DadosOp}

theorem num_nonneg (hV : ∀ i ∈ O.J, 0 < O.Vi i) (t : O.J → Fin (O.nA + 1) → ℕ) :
    0 ≤ O.num1 t + O.num2 t := by
  classical
  have h1 : 0 ≤ O.num1 t := by unfold num1; positivity
  have h2 : 0 ≤ O.num2 t := by
    unfold num2
    refine Finset.sum_nonneg fun I _ => mul_nonneg (Real.exp_pos _).le ?_
    refine Finset.sum_nonneg fun tf _ => mul_nonneg (pesoTf_nonneg hV I tf) ?_
    unfold numPar
    refine Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun l' _ =>
      Finset.sum_nonneg fun Z _ => Finset.sum_nonneg fun Z' _ => ?_
    split_ifs
    · positivity
    · exact le_refl 0
  linarith

open Classical in
theorem nucleo_v_le {Bb : ℝ} {K Pp : ℕ} (H : O.toDados.Hip Bb K Pp) (hV0 : 0 < O.V) {Dd : ℝ}
    (hD : 0 < Dd) (hX : 0 < Dd * O.Y * O.M) {t : O.J → Fin (O.nA + 1) → ℕ}
    (ht : t ∈ O.Tup (O.nA + 1)) {v : ℕ × ℕ} (hv : v ∈ O.Vt Dd t) :
    ∑ s' ∈ O.estados Dd, ‖O.nucleo Dd (v, t) s'‖
      ≤ (1 / ((O.nA + 1 : ℝ) ^ O.J.card)) * ∑ l : O.J → Fin (O.nA + 1), 1 / O.V *
        ∑ g ∈ (Afam O.α O.x O.J).filter (fun g => ∀ i j, g i ≠ t i j),
          ∑ k ∈ Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉,
            (‖Hmin O.L O.A₀ O.Y k (aProd g) (aProd (bPos t l))‖ *
            (((Finset.Icc (-⌈18 * Dd * O.Y⌉) (16 + ⌈18 * Dd * O.Y⌉)).filter
              (fun w₁ => condW v (aProd g) (-(prodTup (dPos t l) : ℤ) * k) w₁)).card : ℝ)) := by
  have hs := mem_Vt ht hv
  refine (soma_nucleo_le Dd (v, t)).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (by positivity)
  refine (soma_termoT_le H hV0 hD hX hs l).trans ?_
  have hV1 : 0 ≤ 1 / O.V := by rw [one_div]; exact inv_nonneg.mpr hV0.le
  split_ifs
  · exact le_refl _
  · rw [zero_mul]
    exact mul_nonneg hV1 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _))

open Classical in
theorem t_le {C θ : ℝ} (hC : Cor101 C θ) (hC0 : 0 ≤ C) {Bb : ℝ} {K Pp : ℕ}
    (H : O.toDados.Hip Bb K Pp) (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ}
    (hD : 0 < Dd) (hA2 : 2 ≤ Dd * O.Y * O.M) (hN2 : 2 ≤ O.N)
    (hδ₁ : O.Y ^ (-(7 / 10 : ℝ)) < 1)
    (hδ₂ : ∀ I ∈ O.J.powerset, I.Nonempty → 100 * Real.exp (-lam O.α O.x (I.sup id)) < 1)
    {εb Nb Sb Hs : ℝ} (hεb0 : 0 ≤ εb) (hNb0 : 0 ≤ Nb) (hSb0 : 0 ≤ Sb) (hHs0 : 0 ≤ Hs)
    (hεb : ∀ t ∈ O.Tup (O.nA + 1), O.len1 t + O.len2 t ≤ εb)
    (hNb : ∀ t ∈ O.Tup (O.nA + 1), O.num1 t + O.num2 t ≤ Nb)
    (hSb : ∀ t ∈ O.Tup (O.nA + 1), ∀ g ∈ Afam O.α O.x O.J, (prodTup t : ℝ) * aProd g ≤ Sb)
    (hHs : ∀ g ∈ Afam O.α O.x O.J, ∀ b' : ℕ,
      ∑ k ∈ Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉, ‖Hmin O.L O.A₀ O.Y k (aProd g) b'‖ ≤ Hs)
    {t : O.J → Fin (O.nA + 1) → ℕ} (ht : t ∈ O.Tup (O.nA + 1)) :
    ∑ v ∈ O.Vt Dd t, (if O.bomR t (rV v) then (0 : ℝ) else 1) *
        ∑ s' ∈ O.estados Dd, ‖O.nucleo Dd (v, t) s'‖
      ≤ Hs * (33 * 15 * (6 / Real.pi ^ 2) * (Dd * O.Y * O.M * O.N) * εb / prodTup t
        + ((2 * ⌈18 * Dd * O.Y⌉ + 17 : ℤ) : ℝ) *
          (C * (Dd * O.Y * O.M) * O.N * Sb ^ 5 * (min (Dd * O.Y * O.M) O.N) ^ (-θ)) * Nb *
          ((Afam O.α O.x O.J).card / O.V)) := by
  have hY := H.hY
  have hV0 : 0 < O.V := Finset.prod_pos fun i _ => hV i i.2
  set A := Dd * O.Y * O.M with hAdef
  have hA0 : 0 < A := by linarith
  have hN0 : 0 < O.N := by linarith
  have hX : 0 < Dd * O.Y * O.M := hA0
  set Wz := ⌈18 * Dd * O.Y⌉ with hWz
  set Wset := Finset.Icc (-Wz) (16 + Wz) with hWset
  set Kset := Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉ with hKset
  set Gset := (Afam O.α O.x O.J).filter (fun g => ∀ i j, g i ≠ t i j) with hGset
  set E₀m := C * A * O.N * Sb ^ 5 * (min A O.N) ^ (-θ) with hE₀m
  set K₁ := 33 * 15 * (6 / Real.pi ^ 2) * (A * O.N) * εb with hK₁
  set K₂ := ((2 * Wz + 17 : ℤ) : ℝ) * E₀m * Nb with hK₂
  set c₀ : ℝ := 1 / ((O.nA + 1 : ℝ) ^ O.J.card) with hc₀
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have hWz0 : 0 ≤ Wz := Int.ceil_nonneg (by positivity)
  have hWcard : (Wset.card : ℝ) = ((2 * Wz + 17 : ℤ) : ℝ) := by
    rw [hWset, Int.card_Icc]
    have e : 16 + Wz + 1 - -Wz = 2 * Wz + 17 := by ring
    rw [e]
    have h17 : 0 ≤ 2 * Wz + 17 := by omega
    exact_mod_cast Int.toNat_of_nonneg h17
  have hE0m : 0 ≤ E₀m := by
    have h2 : 0 ≤ (min A O.N) ^ (-θ) := Real.rpow_nonneg (le_min hA0.le hN0.le) _
    rw [hE₀m]; positivity
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hK₂0 : 0 ≤ K₂ := by
    have : (0 : ℝ) ≤ ((2 * Wz + 17 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ 2 * Wz + 17)
    rw [hK₂]; positivity
  have hc0 : (0 : ℝ) < prodTup t := by exact_mod_cast prodTup_pos ht
  -- 1. cota por v
  have hbad0 : ∀ v, 0 ≤ (if O.bomR t (rV v) then (0 : ℝ) else 1) := fun v => by
    split_ifs <;> norm_num
  have step1 : ∑ v ∈ O.Vt Dd t, (if O.bomR t (rV v) then (0 : ℝ) else 1) *
        ∑ s' ∈ O.estados Dd, ‖O.nucleo Dd (v, t) s'‖
      ≤ ∑ v ∈ O.Vt Dd t, (if O.bomR t (rV v) then (0 : ℝ) else 1) *
        (c₀ * ∑ l : O.J → Fin (O.nA + 1), 1 / O.V * ∑ g ∈ Gset, ∑ k ∈ Kset,
          (‖Hmin O.L O.A₀ O.Y k (aProd g) (aProd (bPos t l))‖ *
          ((Wset.filter (fun w₁ => condW v (aProd g) (-(prodTup (dPos t l) : ℤ) * k) w₁)).card
            : ℝ))) :=
    Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (nucleo_v_le H hV0 hD hX ht hv) (hbad0 v)
  -- 2. troca de ordem
  have step2 := troca4 (O.Vt Dd t) (Finset.univ : Finset (O.J → Fin (O.nA + 1))) Gset Kset
    (fun v => if O.bomR t (rV v) then (0 : ℝ) else 1)
    (fun l g k v => ‖Hmin O.L O.A₀ O.Y k (aProd g) (aProd (bPos t l))‖ *
      ((Wset.filter (fun w₁ => condW v (aProd g) (-(prodTup (dPos t l) : ℤ) * k) w₁)).card : ℝ))
    c₀ (1 / O.V)
  -- 3. cota de cada (l, g, k)
  have step3 : ∀ (l : O.J → Fin (O.nA + 1)), ∀ g ∈ Gset, ∀ k ∈ Kset,
      ∑ v ∈ O.Vt Dd t, (if O.bomR t (rV v) then (0 : ℝ) else 1) *
        (‖Hmin O.L O.A₀ O.Y k (aProd g) (aProd (bPos t l))‖ *
          ((Wset.filter (fun w₁ => condW v (aProd g) (-(prodTup (dPos t l) : ℤ) * k) w₁)).card
            : ℝ))
      ≤ ‖Hmin O.L O.A₀ O.Y k (aProd g) (aProd (bPos t l))‖ *
          (K₁ / ((prodTup t : ℝ) * aProd g) + K₂) := by
    intro l g hg k _
    obtain ⟨hgA, hgt⟩ := Finset.mem_filter.mp hg
    have hIv := cota_alvo hC hC0 HS hA2 hN2 ht hgA (-(prodTup (dPos t l) : ℤ) * k) Wset
    have hcr := conta_ruins hY hV ht hδ₁ hδ₂ (aProd g) (-(prodTup (dPos t l) : ℤ) * k) Wset hIv
    have hM : Dd * O.Y * O.M * O.N * 15 * (6 / Real.pi ^ 2) *
        ∏ p ∈ O.psT t ∪ O.psG g, (1 / ((p : ℝ) + 1))
          ≤ Dd * O.Y * O.M * O.N * 15 * (6 / Real.pi ^ 2) * (1 / ((prodTup t : ℝ) * aProd g)) :=
      mul_le_mul_of_nonneg_left (prod_ps_inv_le HS ht hgA hgt) (by positivity)
    have hM0 : 0 ≤ Dd * O.Y * O.M * O.N * 15 * (6 / Real.pi ^ 2) *
        ∏ p ∈ O.psT t ∪ O.psG g, (1 / ((p : ℝ) + 1)) := by
      have : 0 ≤ ∏ p ∈ O.psT t ∪ O.psG g, (1 / ((p : ℝ) + 1)) :=
        Finset.prod_nonneg fun p _ => by positivity
      positivity
    have hps : ∏ p ∈ O.psT t ∪ O.psG g, (p : ℝ) = (prodTup t : ℝ) * aProd g :=
      prod_ps_eq HS ht hgA hgt
    have hS5 : ((prodTup t : ℝ) * aProd g) ^ 5 ≤ Sb ^ 5 :=
      pow_le_pow_left₀ (by positivity) (hSb t ht g hgA) 5
    have hE : C * (Dd * O.Y * O.M) * O.N * (∏ p ∈ O.psT t ∪ O.psG g, (p : ℝ)) ^ 5 *
        (min (Dd * O.Y * O.M) O.N) ^ (-θ) ≤ E₀m := by
      rw [hps, hE₀m]
      have h2 : 0 ≤ (min A O.N) ^ (-θ) := Real.rpow_nonneg (le_min hA0.le hN0.le) _
      have h3 : 0 ≤ C * A * O.N := by positivity
      calc C * A * O.N * ((prodTup t : ℝ) * aProd g) ^ 5 * (min A O.N) ^ (-θ)
          = (C * A * O.N) * ((prodTup t : ℝ) * aProd g) ^ 5 * (min A O.N) ^ (-θ) := by ring
        _ ≤ (C * A * O.N) * Sb ^ 5 * (min A O.N) ^ (-θ) := by gcongr
    have hE0 : 0 ≤ C * (Dd * O.Y * O.M) * O.N * (∏ p ∈ O.psT t ∪ O.psG g, (p : ℝ)) ^ 5 *
        (min (Dd * O.Y * O.M) O.N) ^ (-θ) := by
      have h1 : 0 ≤ ∏ p ∈ O.psT t ∪ O.psG g, (p : ℝ) := Finset.prod_nonneg fun p _ => by positivity
      have h2 : 0 ≤ (min (Dd * O.Y * O.M) O.N) ^ (-θ) := Real.rpow_nonneg (le_min hA0.le hN0.le) _
      positivity
    have hlen := hεb t ht
    have hnum := hNb t ht
    have hnum0 := num_nonneg hV t
    have hlen0 : 0 ≤ O.len1 t + O.len2 t := by
      have h1 : 0 ≤ O.len1 t := by
        unfold len1
        refine Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ => ?_
        unfold lenCob
        refine Finset.sum_nonneg fun j _ => ?_
        have : 0 ≤ O.Y ^ (-(7 / 10 : ℝ)) := Real.rpow_nonneg hY.le _
        rw [← sub_div]
        apply div_nonneg _ (Nat.cast_nonneg _); linarith
      have h2 : 0 ≤ O.len2 t := by
        unfold len2
        refine Finset.sum_nonneg fun I _ => mul_nonneg (Real.exp_pos _).le ?_
        refine Finset.sum_nonneg fun tf _ => mul_nonneg (pesoTf_nonneg hV I tf) ?_
        unfold lenPar
        refine Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun l' _ =>
          Finset.sum_nonneg fun Z _ => Finset.sum_nonneg fun Z' _ => ?_
        split_ifs
        · unfold lenCob
          refine Finset.sum_nonneg fun j _ => ?_
          have : 0 ≤ 100 * Real.exp (-lam O.α O.x (I.sup id)) := by positivity
          rw [← sub_div]
          apply div_nonneg _ (Nat.cast_nonneg _); linarith
        · exact le_refl 0
      linarith
    -- Σ_v [ruim]·(h·#) = h·Σ_v [ruim]·#
    have e : ∑ v ∈ O.Vt Dd t, (if O.bomR t (rV v) then (0 : ℝ) else 1) *
        (‖Hmin O.L O.A₀ O.Y k (aProd g) (aProd (bPos t l))‖ *
          ((Wset.filter (fun w₁ => condW v (aProd g) (-(prodTup (dPos t l) : ℤ) * k) w₁)).card
            : ℝ))
        = ‖Hmin O.L O.A₀ O.Y k (aProd g) (aProd (bPos t l))‖ *
          ∑ v ∈ O.Vt Dd t, (if O.bomR t (rV v) then (0 : ℝ) else 1) *
            ((Wset.filter (fun w₁ => condW v (aProd g) (-(prodTup (dPos t l) : ℤ) * k) w₁)).card
              : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine hcr.trans ?_
    have hK1 : 33 * (Dd * O.Y * O.M * O.N * 15 * (6 / Real.pi ^ 2) *
        ∏ p ∈ O.psT t ∪ O.psG g, (1 / ((p : ℝ) + 1))) * (O.len1 t + O.len2 t)
        ≤ K₁ / ((prodTup t : ℝ) * aProd g) := by
      calc 33 * (Dd * O.Y * O.M * O.N * 15 * (6 / Real.pi ^ 2) *
            ∏ p ∈ O.psT t ∪ O.psG g, (1 / ((p : ℝ) + 1))) * (O.len1 t + O.len2 t)
          ≤ 33 * (Dd * O.Y * O.M * O.N * 15 * (6 / Real.pi ^ 2) *
              (1 / ((prodTup t : ℝ) * aProd g))) * εb := by
            gcongr
        _ = K₁ / ((prodTup t : ℝ) * aProd g) := by rw [hK₁, hAdef]; ring
    have hK2 : (Wset.card : ℝ) * (C * (Dd * O.Y * O.M) * O.N *
        (∏ p ∈ O.psT t ∪ O.psG g, (p : ℝ)) ^ 5 * (min (Dd * O.Y * O.M) O.N) ^ (-θ)) *
        (O.num1 t + O.num2 t) ≤ K₂ := by
      rw [hK₂, ← hWcard]
      have hW0 : (0 : ℝ) ≤ Wset.card := Nat.cast_nonneg _
      calc (Wset.card : ℝ) * (C * (Dd * O.Y * O.M) * O.N *
            (∏ p ∈ O.psT t ∪ O.psG g, (p : ℝ)) ^ 5 * (min (Dd * O.Y * O.M) O.N) ^ (-θ)) *
            (O.num1 t + O.num2 t)
          ≤ (Wset.card : ℝ) * E₀m * Nb := by gcongr
        _ = (Wset.card : ℝ) * E₀m * Nb := rfl
    linarith
  -- 4. somando sobre k, g, l
  have hL : ((Finset.univ : Finset (O.J → Fin (O.nA + 1))).card : ℝ) = (O.nA + 1 : ℝ) ^ O.J.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; push_cast; ring
  have hsumG : ∑ g ∈ Gset, (1 / (aProd g : ℝ)) ≤ O.V := by
    rw [← soma_inv_aProd]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun g _ _ => by positivity
  have hcardG : (Gset.card : ℝ) ≤ (Afam O.α O.x O.J).card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have step4 : ∀ (l : O.J → Fin (O.nA + 1)),
      ∑ g ∈ Gset, ∑ k ∈ Kset, ∑ v ∈ O.Vt Dd t, (if O.bomR t (rV v) then (0 : ℝ) else 1) *
        (‖Hmin O.L O.A₀ O.Y k (aProd g) (aProd (bPos t l))‖ *
          ((Wset.filter (fun w₁ => condW v (aProd g) (-(prodTup (dPos t l) : ℤ) * k) w₁)).card
            : ℝ))
      ≤ Hs * (K₁ / prodTup t * O.V + K₂ * (Afam O.α O.x O.J).card) := by
    intro l
    calc ∑ g ∈ Gset, ∑ k ∈ Kset, ∑ v ∈ O.Vt Dd t, (if O.bomR t (rV v) then (0 : ℝ) else 1) *
          (‖Hmin O.L O.A₀ O.Y k (aProd g) (aProd (bPos t l))‖ *
            ((Wset.filter (fun w₁ => condW v (aProd g) (-(prodTup (dPos t l) : ℤ) * k) w₁)).card
              : ℝ))
        ≤ ∑ g ∈ Gset, ∑ k ∈ Kset, ‖Hmin O.L O.A₀ O.Y k (aProd g) (aProd (bPos t l))‖ *
            (K₁ / ((prodTup t : ℝ) * aProd g) + K₂) :=
          Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun k hk => step3 l g hg k hk
      _ ≤ ∑ g ∈ Gset, Hs * (K₁ / ((prodTup t : ℝ) * aProd g) + K₂) := by
          refine Finset.sum_le_sum fun g hg => ?_
          rw [← Finset.sum_mul]
          have hgA := (Finset.mem_filter.mp hg).1
          have hR : 0 ≤ K₁ / ((prodTup t : ℝ) * aProd g) + K₂ := by
            have : (0 : ℝ) < aProd g := by exact_mod_cast aProd_pos hgA
            positivity
          exact mul_le_mul_of_nonneg_right (hHs g hgA _) hR
      _ = Hs * (K₁ / prodTup t * ∑ g ∈ Gset, (1 / (aProd g : ℝ)) + K₂ * Gset.card) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.mul_sum]
          congr 1
          rw [Finset.sum_congr rfl (fun g _ => (show K₁ / ((prodTup t : ℝ) * aProd g)
            = K₁ / prodTup t * (1 / (aProd g : ℝ)) by rw [mul_one_div, div_div]))]
          ring
      _ ≤ Hs * (K₁ / prodTup t * O.V + K₂ * (Afam O.α O.x O.J).card) := by
          have : 0 ≤ K₁ / prodTup t := by positivity
          gcongr
  -- 5. juntando
  rw [step2] at step1
  refine step1.trans ?_
  calc c₀ * ∑ l : O.J → Fin (O.nA + 1), 1 / O.V * ∑ g ∈ Gset, ∑ k ∈ Kset,
        ∑ v ∈ O.Vt Dd t, (if O.bomR t (rV v) then (0 : ℝ) else 1) *
          (‖Hmin O.L O.A₀ O.Y k (aProd g) (aProd (bPos t l))‖ *
            ((Wset.filter (fun w₁ => condW v (aProd g) (-(prodTup (dPos t l) : ℤ) * k) w₁)).card
              : ℝ))
      ≤ c₀ * ∑ _l : O.J → Fin (O.nA + 1), 1 / O.V *
          (Hs * (K₁ / prodTup t * O.V + K₂ * (Afam O.α O.x O.J).card)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (step4 l) (by positivity)
    _ = Hs * (K₁ / prodTup t + K₂ * ((Afam O.α O.x O.J).card / O.V)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hL, hc₀]
        field_simp

open Classical in
/-- **Lema 9.4 de Lichtman** (forma explícita, uma escala D), a partir da Corolário 10.1. -/
theorem lema94 {C θ : ℝ} (hC : Cor101 C θ) (hC0 : 0 ≤ C) {Bb : ℝ} {K Pp : ℕ}
    (H : O.toDados.Hip Bb K Pp) (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ}
    (hD : 0 < Dd) (hA2 : 2 ≤ Dd * O.Y * O.M) (hN2 : 2 ≤ O.N)
    (hδ₁ : O.Y ^ (-(7 / 10 : ℝ)) < 1)
    (hδ₂ : ∀ I ∈ O.J.powerset, I.Nonempty → 100 * Real.exp (-lam O.α O.x (I.sup id)) < 1)
    {εb Nb Sb Hs : ℝ} (hεb0 : 0 ≤ εb) (hNb0 : 0 ≤ Nb) (hSb0 : 0 ≤ Sb) (hHs0 : 0 ≤ Hs)
    (hεb : ∀ t ∈ O.Tup (O.nA + 1), O.len1 t + O.len2 t ≤ εb)
    (hNb : ∀ t ∈ O.Tup (O.nA + 1), O.num1 t + O.num2 t ≤ Nb)
    (hSb : ∀ t ∈ O.Tup (O.nA + 1), ∀ g ∈ Afam O.α O.x O.J, (prodTup t : ℝ) * aProd g ≤ Sb)
    (hHs : ∀ g ∈ Afam O.α O.x O.J, ∀ b' : ℕ,
      ∑ k ∈ Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉, ‖Hmin O.L O.A₀ O.Y k (aProd g) b'‖ ≤ Hs) :
    (O.V ^ (O.nA + 1))⁻¹ * ‖O.Pair Dd - O.PairA O.bomL Dd‖
      ≤ 2 * Bb ^ 2 * (Hs * (33 * 15 * (6 / Real.pi ^ 2) * (Dd * O.Y * O.M * O.N) * εb
        + ((2 * ⌈18 * Dd * O.Y⌉ + 17 : ℤ) : ℝ) *
          (C * (Dd * O.Y * O.M) * O.N * Sb ^ 5 * (min (Dd * O.Y * O.M) O.N) ^ (-θ)) * Nb *
          ((O.V ^ (O.nA + 1))⁻¹ * (O.Tup (O.nA + 1)).card *
            ((Afam O.α O.x O.J).card / O.V)))) := by
  have hV0 : 0 < O.V := Finset.prod_pos fun i _ => hV i i.2
  have hκ : 0 < (O.V ^ (O.nA + 1))⁻¹ := inv_pos.mpr (pow_pos hV0 _)
  set κ := (O.V ^ (O.nA + 1))⁻¹ with hκdef
  set K₁ := 33 * 15 * (6 / Real.pi ^ 2) * (Dd * O.Y * O.M * O.N) * εb with hK₁
  set K₂ := ((2 * ⌈18 * Dd * O.Y⌉ + 17 : ℤ) : ℝ) *
    (C * (Dd * O.Y * O.M) * O.N * Sb ^ 5 * (min (Dd * O.Y * O.M) O.N) ^ (-θ)) * Nb with hK₂
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have hA0 : 0 < Dd * O.Y * O.M := by linarith
  have hN0 : 0 < O.N := by linarith
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hP := pair_menos_pairA_le O.bomL Dd H.hBb H.hb
  rw [soma_estados] at hP
  -- termo de cada t
  have hT : ∀ t ∈ O.Tup (O.nA + 1),
      ∑ v ∈ O.Vt Dd t, (if O.bomL (v, t) then (0 : ℝ) else 1) *
        ∑ s' ∈ O.estados Dd, ‖O.nucleo Dd (v, t) s'‖
      ≤ Hs * (K₁ / prodTup t + K₂ * ((Afam O.α O.x O.J).card / O.V)) := by
    intro t ht
    have h := t_le hC hC0 H HS hV hD hA2 hN2 hδ₁ hδ₂ hεb0 hNb0 hSb0 hHs0 hεb hNb hSb hHs ht
    have e1 : (33 * 15 * (6 / Real.pi ^ 2) * (Dd * O.Y * O.M * O.N) * εb) = K₁ := rfl
    rw [e1] at h
    exact h
  have hsum : ∑ t ∈ O.Tup (O.nA + 1), ∑ v ∈ O.Vt Dd t, (if O.bomL (v, t) then (0 : ℝ) else 1) *
        ∑ s' ∈ O.estados Dd, ‖O.nucleo Dd (v, t) s'‖
      ≤ ∑ t ∈ O.Tup (O.nA + 1), Hs * (K₁ / prodTup t + K₂ * ((Afam O.α O.x O.J).card / O.V)) :=
    Finset.sum_le_sum hT
  have hmassa := massa_Tup_le hV (O.nA + 1)
  have hκsum : κ * ∑ t ∈ O.Tup (O.nA + 1), (1 / (prodTup t : ℝ)) ≤ 1 := by
    have e : κ * ∑ t ∈ O.Tup (O.nA + 1), (1 / (prodTup t : ℝ))
        = ∑ t ∈ O.Tup (O.nA + 1), 1 / (O.V ^ (O.nA + 1) * (prodTup t : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hκdef, one_div, one_div, mul_inv]
    rw [e]; exact hmassa
  have hfinal : κ * ∑ t ∈ O.Tup (O.nA + 1), Hs * (K₁ / prodTup t + K₂ * ((Afam O.α O.x O.J).card / O.V))
      ≤ Hs * (K₁ + K₂ * (κ * (O.Tup (O.nA + 1)).card * ((Afam O.α O.x O.J).card / O.V))) := by
    have e : κ * ∑ t ∈ O.Tup (O.nA + 1), Hs * (K₁ / prodTup t + K₂ * ((Afam O.α O.x O.J).card / O.V))
        = Hs * (K₁ * (κ * ∑ t ∈ O.Tup (O.nA + 1), (1 / (prodTup t : ℝ)))
          + K₂ * (κ * (O.Tup (O.nA + 1)).card * ((Afam O.α O.x O.J).card / O.V))) := by
      have e3 : ∀ t ∈ O.Tup (O.nA + 1), Hs * (K₁ / prodTup t + K₂ *
          ((Afam O.α O.x O.J).card / O.V)) = Hs * K₁ * (1 / (prodTup t : ℝ)) +
          Hs * K₂ * ((Afam O.α O.x O.J).card / O.V) := fun t _ => by ring
      rw [Finset.sum_congr rfl e3, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul]
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hκsum hK₁0
    gcongr
    linarith
  calc κ * ‖O.Pair Dd - O.PairA O.bomL Dd‖
      ≤ κ * (2 * Bb ^ 2 * ∑ t ∈ O.Tup (O.nA + 1), ∑ v ∈ O.Vt Dd t,
          (if O.bomL (v, t) then (0 : ℝ) else 1) * ∑ s' ∈ O.estados Dd, ‖O.nucleo Dd (v, t) s'‖) :=
        mul_le_mul_of_nonneg_left hP hκ.le
    _ = 2 * Bb ^ 2 * (κ * ∑ t ∈ O.Tup (O.nA + 1), ∑ v ∈ O.Vt Dd t,
          (if O.bomL (v, t) then (0 : ℝ) else 1) * ∑ s' ∈ O.estados Dd, ‖O.nucleo Dd (v, t) s'‖) := by
        ring
    _ ≤ 2 * Bb ^ 2 * (κ * ∑ t ∈ O.Tup (O.nA + 1),
          Hs * (K₁ / prodTup t + K₂ * ((Afam O.α O.x O.J).card / O.V))) := by
        gcongr
    _ ≤ 2 * Bb ^ 2 * (Hs * (K₁ + K₂ * (κ * (O.Tup (O.nA + 1)).card *
          ((Afam O.α O.x O.J).card / O.V)))) := by
        gcongr
    _ = _ := by ring

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.t_le
#print axioms H1Lichtman.DadosOp.lema94
