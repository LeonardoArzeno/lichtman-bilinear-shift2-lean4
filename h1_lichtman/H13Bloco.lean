/-
# A forma bilinear da aresta limpa num bloco do reticulado   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue até terminar". Lichtman (11.9)–(11.11) com Lü–Wang–Wu (4.42)–(4.46): num
  bloco de posições com as mesmas retas módulo os primos de d, as coordenadas do reticulado Λ_d numa
  base reduzida ficam numa caixa A′ × B′ com A′B′ ≍ Y, e a forma bilinear de núcleo
  ψ₁(det/(dY))·e(θ·det/d) é pequena para θ nos arcos menores.

DEFINIÇÕES
  zv v = (x, y) ∈ ℤ²;  wstar v₀ = (−x₀, −y₀), com det(v₀, w*) = 1;
  coordB v₀ d v = (det(v, w*), det(v₀, v)/d);  alfaB v₀ d = −d·r_{v₀};
  Cbloco c Y Q N Ξ = Chat·[(6cY^{0,8}+1) + 2((72c²+12c)Y/(Q+1) + 4cY^{1/2}(1+log N) + 3(6cY^{0,8}+1)
                      + N(1+log N))] + (48c²Y + 8cY^{1/2} + 6cY^{0,8} + 1)·2Cpsi/Ξ.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `longe_de_menor` : θ fora dos arcos maiores ⟹ LongeRac ⌊L^{A₀}⌋ (2L^{A₀}/Y) θ.
  * `caixa_reduzida` : sob a condição diofantina do primeiro teste existem λ ∈ [Y^{−0,8}, Y^{−1/2}] e uma
    mudança de base unimodular κ que leva {normaM(vetL) ≤ c} para [−3c/λ, 3c/λ] × [−2cYλ, 2cYλ].
  * `detN_coordB` : no bloco, det(v, v') = d·det(coordB v, coordB v').
  * `vetL_coordB` : vetL Y α (coordB v) = (det(v₀, v)/(dY), x/x₀).
  * `cota_Cbloco` : Chat·gramBom2 + (4B+1)(2A+1)·2Cpsi/Ξ ≤ Cbloco na caixa, uniformemente em λ.
  * `transfere_caixa`, `norma_transfere` : mudança de índices injetiva para a caixa.
  * `bilinear_bloco` : |Σ_{v∈S, v'∈T} x(v)y(v')·ψ₁(det(v,v')/(dY))·e(θ·det(v,v')/d)| ≤ Cbloco·‖x‖₂‖y‖₂,
    se v₀ é primitivo e passa o primeiro teste com d, todo v ∈ S ∪ T tem d | det(v₀, v),
    |det(v₀, v)| ≤ c·d·Y e x ≤ 16x₀ (c ≥ 16), e θ é LongeRac Q δ com 1/(N+1) + Ξ/Y ≤ δ.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * a condição diofantina é o primeiro teste de bom estado (9.15) (`teste1`, H13BomEstado);
    as demais vêm da partição em blocos.
-/
import H13LimpaFina
import H13Reticulado
import H13Cruas
import Mathlib.Tactic

open Finset CircleMethod

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. Arcos menores ⟹ longe das frações -/

/-- Fora dos arcos maiores, `θ` dista mais que `raio` de toda fração de denominador ≤ L^{A₀}. -/
theorem longe_de_menor {L A₀ Y θ : ℝ} (hθ : θ ∉ arcoMaior L A₀ Y) :
    LongeRac ⌊L ^ A₀⌋₊ (raio L A₀ Y) θ := by
  intro q hq1 hqQ j
  by_contra hle
  push Not at hle
  apply hθ
  set r : ℚ := (j : ℚ) / q with hr
  have hden_dvd : (r.den : ℤ) ∣ (q : ℤ) := by
    have h := Rat.den_dvd j q
    rw [Rat.divInt_eq_div] at h
    push_cast at h
    exact h
  have hden_le : r.den ≤ q := by
    have h := Int.le_of_dvd (by exact_mod_cast (show 0 < q by omega)) hden_dvd
    exact_mod_cast h
  have hcopR : IsCoprime r.num (r.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h := r.reduced
    rw [Int.gcd_eq_natAbs]
    simpa using h
  have hfrac : (j : ℝ) / q = (r.num : ℝ) / r.den := by
    have h1 : ((r : ℚ) : ℝ) = (j : ℝ) / q := by rw [hr]; push_cast; ring
    have h2 : ((r : ℚ) : ℝ) = (r.num : ℝ) / r.den := Rat.cast_def r
    rw [← h1, h2]
  have h1L : 1 ≤ L ^ A₀ := Nat.floor_pos.mp (by omega)
  simp only [arcoMaior, Set.mem_iUnion, Set.mem_setOf_eq]
  refine ⟨r.den, r.num, ⟨r.den_pos, ?_, hcopR⟩, ?_⟩
  · have h1 : (r.den : ℝ) ≤ q := by exact_mod_cast hden_le
    have h2 : (q : ℝ) ≤ ⌊L ^ A₀⌋₊ := by exact_mod_cast hqQ
    have h3 : (⌊L ^ A₀⌋₊ : ℝ) ≤ L ^ A₀ := Nat.floor_le (by linarith)
    linarith
  · rw [← hfrac]; exact hle

/-! ## 2. A caixa reduzida -/

theorem mem_intervaloZ_de_abs {a : ℤ} {t : ℝ} (h : |(a : ℝ)| ≤ t) : a ∈ intervaloZ ⌊t⌋₊ := by
  rw [mem_intervaloZ]
  have h1 : ((a.natAbs : ℕ) : ℝ) ≤ t := by
    rw [Nat.cast_natAbs, Int.cast_abs]; exact h
  have h2 : a.natAbs ≤ ⌊t⌋₊ := Nat.le_floor h1
  omega

theorem detZ_coord (k₀ k₂ k k' : ℤ × ℤ) :
    detZ (detZ k k₂, detZ k₀ k) (detZ k' k₂, detZ k₀ k') = detZ k k' * detZ k₀ k₂ := by
  unfold detZ; ring

/-- **A caixa do reticulado** (LWW (4.42)–(4.44)): sob a condição diofantina do primeiro teste,
existe uma mudança de base unimodular que leva a região `normaM(vetL) ≤ c` para a caixa
`[−3c/λ, 3c/λ] × [−2cYλ, 2cYλ]`, com `Y^{−0,8} ≤ λ ≤ Y^{−1/2}`. -/
theorem caixa_reduzida {Y α c : ℝ} (hY : 1 ≤ Y)
    (hdio : ∀ k : ℤ, 1 ≤ k → (k : ℝ) ≤ Y ^ (0.2 : ℝ) → ∀ j : ℤ, Y ^ (-(0.7 : ℝ)) < |k * α - j|) :
    ∃ lam : ℝ, Y ^ (-(0.8 : ℝ)) ≤ lam ∧ lam ≤ Y ^ (-(1 / 2 : ℝ)) ∧
      ∃ κ : ℤ × ℤ → ℤ × ℤ, Function.Injective κ ∧ (∀ k k', detZ (κ k) (κ k') = detZ k k') ∧
        ∀ k, normaM (vetL Y α k) ≤ c →
          κ k ∈ intervaloZ ⌊3 * c / lam⌋₊ ×ˢ intervaloZ ⌊2 * c * Y * lam⌋₊ := by
  have hY0 : 0 < Y := by linarith
  obtain ⟨k₀, hk₀, hle, hmin⟩ := existe_minimo hY α
  have hlo : Y ^ (-(0.8 : ℝ)) ≤ normaM (vetL Y α k₀) := curto_grande hY hdio hk₀
  have hlam0 : 0 < normaM (vetL Y α k₀) := lt_of_lt_of_le (Real.rpow_pos_of_pos hY0 _) hlo
  have hg := minimo_primitivo hk₀ hlam0 hmin
  obtain ⟨k₂, hk₂⟩ := completa_base hg
  have hlam2 : normaM (vetL Y α k₀) ^ 2 ≤ 1 / Y := by
    have h1 : normaM (vetL Y α k₀) ^ 2 ≤ (Y ^ (-(1 / 2 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hlam0.le hle 2
    have h2 : (Y ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / Y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
      norm_num
      rw [Real.rpow_neg_one]
    linarith
  obtain ⟨k₂', hdet, hnorm⟩ := base_reduzida hY0 hk₂ rfl hlam0 hlam2
  refine ⟨normaM (vetL Y α k₀), hlo, hle, fun k => (detZ k k₂', detZ k₀ k), ?_, ?_, ?_⟩
  · intro k k' h
    have h1 : detZ k k₂' = detZ k' k₂' := congrArg Prod.fst h
    have h2 : detZ k₀ k = detZ k₀ k' := congrArg Prod.snd h
    rw [decomp_cramer hdet k, decomp_cramer hdet k', h1, h2]
  · intro k k'
    simp only
    rw [detZ_coord, hdet, mul_one]
  · intro k hk
    obtain ⟨h1, h2⟩ := coordenadas_caixa hY0 rfl hlam0 hnorm hk
    exact Finset.mem_product.mpr ⟨mem_intervaloZ_de_abs (by push_cast at h1 ⊢; exact h1),
      mem_intervaloZ_de_abs (by push_cast at h2 ⊢; exact h2)⟩

/-! ## 3. Coordenadas relativas a um ponto do bloco -/

/-- O vetor inteiro de `v`. -/
def zv (v : ℕ × ℕ) : ℤ × ℤ := ((v.1 : ℤ), (v.2 : ℤ))

theorem detN_eq_detZ (v v' : ℕ × ℕ) : detN v v' = detZ (zv v) (zv v') := by
  unfold detN detZ zv; ring

theorem zv_inj {v v' : ℕ × ℕ} (h : zv v = zv v') : v = v' := by
  unfold zv at h
  have h1 : (v.1 : ℤ) = v'.1 := congrArg Prod.fst h
  have h2 : (v.2 : ℤ) = v'.2 := congrArg Prod.snd h
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- O complemento `w*` com `det(v, w*) = 1`. -/
noncomputable def wstar (v : ℕ × ℕ) : ℤ × ℤ := (-(x0V v : ℤ), -y0V v)

theorem det_wstar {v : ℕ × ℕ} (hx : 1 ≤ v.1) (hcop : Nat.Coprime v.1 v.2) :
    detZ (zv v) (wstar v) = 1 := by
  have h := y0V_spec hx hcop
  unfold detZ zv wstar
  simp only
  linear_combination -h

/-- As coordenadas `(h, ℓ) = (det(v, w*), det(v₀, v)/d)` relativas a `v₀`. -/
noncomputable def coordB (v₀ : ℕ × ℕ) (d : ℕ) (v : ℕ × ℕ) : ℤ × ℤ :=
  (detZ (zv v) (wstar v₀), detN v₀ v / d)

theorem decomp_coordB {v₀ : ℕ × ℕ} (hx : 1 ≤ v₀.1) (hcop : Nat.Coprime v₀.1 v₀.2) (v : ℕ × ℕ) :
    zv v = detN v₀ v • wstar v₀ + detZ (zv v) (wstar v₀) • zv v₀ := by
  rw [detN_eq_detZ]
  exact decomp_cramer (det_wstar hx hcop) (zv v)

theorem detZ_comb (w z : ℤ × ℤ) (a b a' b' : ℤ) :
    detZ (a • w + b • z) (a' • w + b' • z) = (a * b' - b * a') * detZ w z := by
  unfold detZ
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem detZ_mk (a b a' b' : ℤ) : detZ (a, b) (a', b') = a * b' - b * a' := rfl

/-- `det(v, v') = d·det(coordB v, coordB v')` no mesmo bloco. -/
theorem detN_coordB {v₀ : ℕ × ℕ} (hx : 1 ≤ v₀.1) (hcop : Nat.Coprime v₀.1 v₀.2) {d : ℕ}
    {v v' : ℕ × ℕ} (hv : (d : ℤ) ∣ detN v₀ v) (hv' : (d : ℤ) ∣ detN v₀ v') :
    detN v v' = d * detZ (coordB v₀ d v) (coordB v₀ d v') := by
  obtain ⟨m, hm⟩ := hv
  obtain ⟨m', hm'⟩ := hv'
  have hw := det_wstar hx hcop
  have hw' : detZ (wstar v₀) (zv v₀) = -1 := by rw [detZ_anti, hw]
  have eL : detN v v' = (detN v₀ v * detZ (zv v') (wstar v₀) -
      detZ (zv v) (wstar v₀) * detN v₀ v') * (-1) := by
    have e1 := decomp_coordB hx hcop v
    have e2 := decomp_coordB hx hcop v'
    calc detN v v' = detZ (zv v) (zv v') := detN_eq_detZ v v'
      _ = detZ (detN v₀ v • wstar v₀ + detZ (zv v) (wstar v₀) • zv v₀)
            (detN v₀ v' • wstar v₀ + detZ (zv v') (wstar v₀) • zv v₀) := by rw [← e1, ← e2]
      _ = _ := by rw [detZ_comb, hw']
  have ec : detZ (coordB v₀ d v) (coordB v₀ d v') =
      detZ (zv v) (wstar v₀) * (detN v₀ v' / d) - (detN v₀ v / d) * detZ (zv v') (wstar v₀) := rfl
  rw [eL, ec]
  by_cases h0 : (d : ℤ) = 0
  · rw [hm, hm', h0]; simp
  · rw [hm, hm', Int.mul_ediv_cancel_left _ h0, Int.mul_ediv_cancel_left _ h0]
    ring

/-- O `α` do bloco: `α = −d·r_{v₀}`. -/
noncomputable def alfaB (v₀ : ℕ × ℕ) (d : ℕ) : ℝ := -(d : ℝ) * rV v₀

/-- `vetL Y α (coordB v) = (det(v₀,v)/(dY), x/x₀)`. -/
theorem vetL_coordB {v₀ : ℕ × ℕ} (hx : 1 ≤ v₀.1) (hcop : Nat.Coprime v₀.1 v₀.2) {d : ℕ}
    (hd : 0 < d) {v : ℕ × ℕ} (hv : (d : ℤ) ∣ detN v₀ v) (Y : ℝ) :
    vetL Y (alfaB v₀ d) (coordB v₀ d v) = (((detN v₀ v : ℝ) / d) / Y, (v.1 : ℝ) / v₀.1) := by
  obtain ⟨m, hm⟩ := hv
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hx0 : (v₀.1 : ℝ) ≠ 0 := (show (0 : ℝ) < v₀.1 by exact_mod_cast hx).ne'
  have e1 := decomp_coordB hx hcop v
  have e1x : (v.1 : ℤ) = detN v₀ v * (-(x0V v₀ : ℤ)) + detZ (zv v) (wstar v₀) * v₀.1 := by
    have := congrArg Prod.fst e1
    simp only [zv, wstar, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
    exact this
  unfold vetL coordB alfaB
  rw [hm, Int.mul_ediv_cancel_left _ hd0]
  simp only
  rw [hm] at e1x
  have e1r : (v.1 : ℝ) = (d : ℝ) * m * (-(x0V v₀ : ℝ)) + (detZ (zv v) (wstar v₀) : ℝ) * v₀.1 := by
    exact_mod_cast e1x
  ext
  · simp only; push_cast; field_simp
  · simp only
    rw [rV_eq, e1r]
    field_simp
    ring


/-! ## 4. A constante do bloco -/

theorem Chat_nonneg : 0 ≤ Chat := MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)

/-- A constante de um bloco: cota de `Chat·gramBom2 + (4B+1)(2A+1)·2Cpsi/Ξ` na caixa
`A = ⌊3c/λ⌋`, `B = ⌊2cYλ⌋`, uniforme em `λ ∈ [Y^{−0,8}, Y^{−1/2}]`. -/
noncomputable def Cbloco (c Y : ℝ) (Q N : ℕ) (Ξ : ℝ) : ℝ :=
  Chat * ((6 * c * Y ^ (0.8 : ℝ) + 1) + 2 * ((72 * c ^ 2 + 12 * c) * Y / ((Q : ℝ) + 1) +
    4 * c * Y ^ (1 / 2 : ℝ) * (1 + Real.log N) + 3 * (6 * c * Y ^ (0.8 : ℝ) + 1) +
    N * (1 + Real.log N))) +
  (48 * c ^ 2 * Y + 8 * c * Y ^ (1 / 2 : ℝ) + 6 * c * Y ^ (0.8 : ℝ) + 1) * (Cpsi * (2 / Ξ))

theorem cota_Cbloco {Y c lam : ℝ} (hY : 1 ≤ Y) (hc : 0 ≤ c)
    (hl1 : Y ^ (-(0.8 : ℝ)) ≤ lam) (hl2 : lam ≤ Y ^ (-(1 / 2 : ℝ))) {Q N : ℕ} (hN : 1 ≤ N)
    {Ξ : ℝ} (hΞ : 0 < Ξ) :
    Chat * gramBom2 ⌊3 * c / lam⌋₊ ⌊2 * c * Y * lam⌋₊ Q N +
      ((4 * ⌊2 * c * Y * lam⌋₊ + 1 : ℕ) : ℝ) * ((2 * ⌊3 * c / lam⌋₊ + 1 : ℕ) : ℝ) * (Cpsi * (2 / Ξ))
      ≤ Cbloco c Y Q N Ξ := by
  have hY0 : 0 < Y := by linarith
  have hlam0 : 0 < lam := lt_of_lt_of_le (Real.rpow_pos_of_pos hY0 _) hl1
  have hl1' : 1 / lam ≤ Y ^ (0.8 : ℝ) := by
    rw [div_le_iff₀ hlam0]
    have h := mul_le_mul_of_nonneg_left hl1 (Real.rpow_nonneg hY0.le (0.8 : ℝ))
    rw [← Real.rpow_add hY0] at h
    norm_num at h
    linarith
  have hlam1 : lam ≤ 1 := hl2.trans (Real.rpow_le_one_of_one_le_of_nonpos hY (by norm_num))
  have hYl : Y * lam ≤ Y ^ (1 / 2 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hl2 hY0.le
    have e : Y * Y ^ (-(1 / 2 : ℝ)) = Y ^ (1 / 2 : ℝ) := by
      rw [show Y * Y ^ (-(1 / 2 : ℝ)) = Y ^ (1 : ℝ) * Y ^ (-(1 / 2 : ℝ)) by rw [Real.rpow_one],
        ← Real.rpow_add hY0]
      norm_num
    linarith
  set A := ⌊3 * c / lam⌋₊ with hAdef
  set B := ⌊2 * c * Y * lam⌋₊ with hBdef
  have hA : (A : ℝ) ≤ 3 * c / lam := Nat.floor_le (by positivity)
  have hB : (B : ℝ) ≤ 2 * c * Y * lam := Nat.floor_le (by positivity)
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hA' : 2 * (A : ℝ) ≤ 6 * c / lam := by
    have : 6 * c / lam = 2 * (3 * c / lam) := by ring
    linarith
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hc3 : 3 * c / lam ≤ 3 * c * Y ^ (0.8 : ℝ) := by
    have : 3 * c / lam = 3 * c * (1 / lam) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hl1' (by positivity)
  have hlogN : 0 ≤ 1 + Real.log N := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN); linarith
  have hY8 : 0 ≤ Y ^ (0.8 : ℝ) := Real.rpow_nonneg hY0.le _
  have hY12 : 0 ≤ Y ^ (1 / 2 : ℝ) := Real.rpow_nonneg hY0.le _
  -- os termos de gramBom2
  have t1 : (2 * A + 1 : ℝ) ≤ 6 * c * Y ^ (0.8 : ℝ) + 1 := by linarith
  have t1' : ((2 * A + 1 : ℕ) : ℝ) ≤ 6 * c * Y ^ (0.8 : ℝ) + 1 := by push_cast; linarith
  have t2 : ((2 * B : ℕ) : ℝ) / ((Q : ℝ) + 1) * (3 * ((2 * A + 1 : ℕ) : ℝ)) ≤
      (72 * c ^ 2 + 12 * c) * Y / ((Q : ℝ) + 1) := by
    have hQ : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hQ]
    push_cast
    have e1 : (2 * (B : ℝ)) * (3 * (2 * A + 1)) ≤ (4 * c * Y * lam) * (3 * (6 * c / lam + 1)) := by
      apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have e2 : (4 * c * Y * lam) * (3 * (6 * c / lam + 1)) = 72 * c ^ 2 * Y + 12 * c * Y * lam := by
      field_simp
      ring
    have e3 : 12 * c * Y * lam ≤ 12 * c * Y := by
      have := mul_le_mul_of_nonneg_left hlam1 (show 0 ≤ 12 * c * Y by positivity)
      linarith
    nlinarith
  have t3 : ((2 * B : ℕ) : ℝ) * (1 + Real.log N) ≤ 4 * c * Y ^ (1 / 2 : ℝ) * (1 + Real.log N) := by
    apply mul_le_mul_of_nonneg_right _ hlogN
    push_cast
    have := mul_le_mul_of_nonneg_left hYl (show 0 ≤ 4 * c by positivity)
    nlinarith
  have hG : gramBom2 A B Q N ≤ (6 * c * Y ^ (0.8 : ℝ) + 1) + 2 * ((72 * c ^ 2 + 12 * c) * Y /
      ((Q : ℝ) + 1) + 4 * c * Y ^ (1 / 2 : ℝ) * (1 + Real.log N) +
      3 * (6 * c * Y ^ (0.8 : ℝ) + 1) + N * (1 + Real.log N)) := by
    unfold gramBom2
    have t4 : 3 * ((2 * A + 1 : ℕ) : ℝ) ≤ 3 * (6 * c * Y ^ (0.8 : ℝ) + 1) := by linarith
    linarith
  -- a cauda
  have hT : ((4 * B + 1 : ℕ) : ℝ) * ((2 * A + 1 : ℕ) : ℝ) ≤
      48 * c ^ 2 * Y + 8 * c * Y ^ (1 / 2 : ℝ) + 6 * c * Y ^ (0.8 : ℝ) + 1 := by
    push_cast
    have e1 : (4 * (B : ℝ) + 1) * (2 * A + 1) ≤ (8 * c * Y * lam + 1) * (6 * c / lam + 1) := by
      apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have e2 : (8 * c * Y * lam + 1) * (6 * c / lam + 1) =
        48 * c ^ 2 * Y + 8 * c * (Y * lam) + 6 * c / lam + 1 := by
      field_simp
      ring
    have e3 : 8 * c * (Y * lam) ≤ 8 * c * Y ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hYl (by positivity)
    have e4 : 6 * c / lam ≤ 6 * c * Y ^ (0.8 : ℝ) := by
      have : 6 * c / lam = 6 * c * (1 / lam) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hl1' (by positivity)
    linarith
  have hCp : 0 ≤ Cpsi * (2 / Ξ) := mul_nonneg Cpsi_nonneg (by positivity)
  unfold Cbloco
  have := mul_le_mul_of_nonneg_left hG Chat_nonneg
  have := mul_le_mul_of_nonneg_right hT hCp
  linarith

/-! ## 5. Transferência para a caixa -/

theorem push_soma {α β : Type*} [DecidableEq β] (K : α → β) (S : Finset α) (R : Finset β)
    (hS : ∀ v ∈ S, K v ∈ R) (x : α → ℂ) (g : β → ℂ) :
    ∑ k ∈ R, (∑ v ∈ S, if K v = k then x v else 0) * g k = ∑ v ∈ S, x v * g (K v) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq R (K v) (fun k => x v * g k), if_pos (hS v hv)]

theorem transfere_caixa {α β : Type*} [DecidableEq β] (K : α → β) (S T : Finset α) (R : Finset β)
    (hS : ∀ v ∈ S, K v ∈ R) (hT : ∀ v ∈ T, K v ∈ R) (x y : α → ℂ) (F : β → β → ℂ) :
    ∑ v ∈ S, ∑ v' ∈ T, x v * y v' * F (K v) (K v') =
      ∑ k ∈ R, ∑ k' ∈ R, (∑ v ∈ S, if K v = k then x v else 0) *
        (∑ v' ∈ T, if K v' = k' then y v' else 0) * F k k' := by
  symm
  calc ∑ k ∈ R, ∑ k' ∈ R, (∑ v ∈ S, if K v = k then x v else 0) *
        (∑ v' ∈ T, if K v' = k' then y v' else 0) * F k k'
      = ∑ k ∈ R, (∑ v ∈ S, if K v = k then x v else 0) *
          ∑ k' ∈ R, (∑ v' ∈ T, if K v' = k' then y v' else 0) * F k k' := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k' _ => ?_)
        ring
    _ = ∑ v ∈ S, x v * ∑ k' ∈ R, (∑ v' ∈ T, if K v' = k' then y v' else 0) * F (K v) k' :=
        push_soma K S R hS x (fun k => ∑ k' ∈ R, (∑ v' ∈ T, if K v' = k' then y v' else 0) * F k k')
    _ = ∑ v ∈ S, x v * ∑ v' ∈ T, y v' * F (K v) (K v') := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [push_soma K T R hT y (fun k' => F (K v) k')]
    _ = ∑ v ∈ S, ∑ v' ∈ T, x v * y v' * F (K v) (K v') := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun v' _ => ?_)
        ring

theorem norma_transfere {α β : Type*} [DecidableEq α] [DecidableEq β] (K : α → β) (S : Finset α)
    (R : Finset β) (hS : ∀ v ∈ S, K v ∈ R) (hinj : Set.InjOn K S) (x : α → ℂ) :
    ∑ k ∈ R, ‖∑ v ∈ S, if K v = k then x v else 0‖ ^ 2 = ∑ v ∈ S, ‖x v‖ ^ 2 := by
  have hval : ∀ v ∈ S, (∑ v' ∈ S, if K v' = K v then x v' else 0) = x v := by
    intro v hv
    rw [Finset.sum_eq_single v]
    · rw [if_pos rfl]
    · intro v' hv' hne
      rw [if_neg (fun h => hne (hinj hv' hv h))]
    · intro h; exact absurd hv h
  have hzero : ∀ k ∈ R, k ∉ S.image K → (∑ v ∈ S, if K v = k then x v else 0) = 0 := by
    intro k _ hk
    refine Finset.sum_eq_zero (fun v hv => ?_)
    rw [if_neg (fun h => hk (Finset.mem_image.mpr ⟨v, hv, h⟩))]
  have hsub : S.image K ⊆ R := by
    intro k hk
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
    exact hS v hv
  rw [← Finset.sum_subset hsub (fun k hk hk' => by rw [hzero k hk hk', norm_zero]; ring)]
  rw [Finset.sum_image (fun v hv v' hv' h => hinj hv hv' h)]
  exact Finset.sum_congr rfl (fun v hv => by rw [hval v hv])

/-! ## 6. A forma bilinear de um bloco -/

/-- **A aresta limpa num bloco** (LWW (4.42)–(4.46)): para posições com o mesmo padrão de retas que
`v₀` (`d | det(v₀, v)`), perto de `v₀` (`|det(v₀, v)| ≤ c·d·Y`, `x/x₀ ≤ 16`) e `v₀` bom (primeiro
teste), a forma bilinear de núcleo `ψ₁(det/(dY))·e(θ·det/d)` é ≤ `Cbloco·‖x‖·‖y‖`. -/
theorem bilinear_bloco {Y : ℝ} (hY : 1 ≤ Y) {d : ℕ} (hd : 0 < d) {v₀ : ℕ × ℕ} (hx0 : 1 ≤ v₀.1)
    (hcop0 : Nat.Coprime v₀.1 v₀.2)
    (hdio : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Y ^ (1 / 5 : ℝ) → ∀ k : ℤ,
      Y ^ (-(7 / 10 : ℝ)) < |(m : ℝ) * d * rV v₀ - k|)
    {c : ℝ} (hc : 16 ≤ c) (S T : Finset (ℕ × ℕ))
    (hST : ∀ v ∈ S ∪ T, (d : ℤ) ∣ detN v₀ v ∧ |(detN v₀ v : ℝ)| ≤ c * d * Y ∧
      (v.1 : ℝ) ≤ 16 * v₀.1)
    {Q N : ℕ} (hN : 1 ≤ N) {δ Ξ θ : ℝ} (hΞ : 0 < Ξ) (hδ : 1 / ((N : ℝ) + 1) + Ξ / Y ≤ δ)
    (hθ : LongeRac Q δ θ) (x y : ℕ × ℕ → ℂ) :
    ‖∑ v ∈ S, ∑ v' ∈ T, x v * y v' * ((psi1 (((detN v v' / d : ℤ) : ℝ) / Y) : ℂ) *
        ee (θ * ((detN v v' / d : ℤ) : ℝ)))‖
      ≤ Cbloco c Y Q N Ξ * Real.sqrt (∑ v ∈ S, ‖x v‖ ^ 2) *
          Real.sqrt (∑ v' ∈ T, ‖y v'‖ ^ 2) := by
  classical
  have hY0 : 0 < Y := by linarith
  have hd0r : (0 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  -- a condição diofantina para α = −d·r
  have hdio' : ∀ k : ℤ, 1 ≤ k → (k : ℝ) ≤ Y ^ (0.2 : ℝ) → ∀ j : ℤ,
      Y ^ (-(0.7 : ℝ)) < |k * alfaB v₀ d - j| := by
    intro k hk hkY j
    have hkn : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      have : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hm := hdio k.toNat (by omega) (by
      rw [hkn, show (1 / 5 : ℝ) = (0.2 : ℝ) by norm_num]; exact hkY) (-j)
    rw [hkn, show (-(7 / 10 : ℝ)) = (-(0.7 : ℝ)) by norm_num] at hm
    unfold alfaB
    have e : (k : ℝ) * (-(d : ℝ) * rV v₀) - j = -((k : ℝ) * d * rV v₀ - ((-j : ℤ) : ℝ)) := by
      push_cast; ring
    rw [e, abs_neg]; exact hm
  obtain ⟨lam, hl1, hl2, κ, hinj, hdet, hbox⟩ := caixa_reduzida (c := c) hY hdio'
  set K : ℕ × ℕ → ℤ × ℤ := fun v => κ (coordB v₀ d v) with hK
  have hKR : ∀ v ∈ S ∪ T, K v ∈ intervaloZ ⌊3 * c / lam⌋₊ ×ˢ intervaloZ ⌊2 * c * Y * lam⌋₊ := by
    intro v hv
    obtain ⟨hdv, hdet', hx⟩ := hST v hv
    apply hbox
    rw [vetL_coordB hx0 hcop0 hd hdv]
    unfold normaM
    apply max_le
    · rw [abs_div, abs_div, abs_of_pos hY0, abs_of_pos hd0r, div_div, div_le_iff₀ (by positivity)]
      exact le_of_le_of_eq hdet' (by ring)
    · have hx0r : (0 : ℝ) < v₀.1 := by exact_mod_cast hx0
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hx0r]
      exact hx.trans (mul_le_mul_of_nonneg_right hc hx0r.le)
  have hKdet : ∀ v ∈ S ∪ T, ∀ v' ∈ S ∪ T, detN v v' / d = detZ (K v) (K v') := by
    intro v hv v' hv'
    simp only [hK]
    rw [hdet, detN_coordB hx0 hcop0 (hST v hv).1 (hST v' hv').1, Int.mul_ediv_cancel_left _ hd0]
  have hKinj : Set.InjOn K ↑(S ∪ T) := by
    intro v hv v' hv' h
    have hc' : coordB v₀ d v = coordB v₀ d v' := hinj h
    apply zv_inj
    rw [decomp_coordB hx0 hcop0 v, decomp_coordB hx0 hcop0 v']
    have h1 : detZ (zv v) (wstar v₀) = detZ (zv v') (wstar v₀) := congrArg Prod.fst hc'
    have h2 : detN v₀ v / d = detN v₀ v' / d := congrArg Prod.snd hc'
    have h3 : detN v₀ v = detN v₀ v' := by
      obtain ⟨m, hm⟩ := (hST v hv).1
      obtain ⟨m', hm'⟩ := (hST v' hv').1
      rw [hm, hm', Int.mul_ediv_cancel_left _ hd0, Int.mul_ediv_cancel_left _ hd0] at h2
      rw [hm, hm', h2]
    rw [h1, h3]
  have hS' : ∀ v ∈ S, K v ∈ intervaloZ ⌊3 * c / lam⌋₊ ×ˢ intervaloZ ⌊2 * c * Y * lam⌋₊ :=
    fun v hv => hKR v (Finset.mem_union_left _ hv)
  have hT' : ∀ v ∈ T, K v ∈ intervaloZ ⌊3 * c / lam⌋₊ ×ˢ intervaloZ ⌊2 * c * Y * lam⌋₊ :=
    fun v hv => hKR v (Finset.mem_union_right _ hv)
  have hinjS : Set.InjOn K ↑S :=
    Set.InjOn.mono (Finset.coe_subset.mpr Finset.subset_union_left) hKinj
  have hinjT : Set.InjOn K ↑T :=
    Set.InjOn.mono (Finset.coe_subset.mpr Finset.subset_union_right) hKinj
  have e1 : ∑ v ∈ S, ∑ v' ∈ T, x v * y v' * ((psi1 (((detN v v' / d : ℤ) : ℝ) / Y) : ℂ) *
        ee (θ * ((detN v v' / d : ℤ) : ℝ))) =
      ∑ v ∈ S, ∑ v' ∈ T, x v * y v' * ((psi1 ((detZ (K v) (K v') : ℝ) / Y) : ℂ) *
        stdExp (θ * detZ (K v) (K v'))) := by
    refine Finset.sum_congr rfl (fun v hv => Finset.sum_congr rfl (fun v' hv' => ?_))
    rw [hKdet v (Finset.mem_union_left _ hv) v' (Finset.mem_union_right _ hv'), ee_eq_stdExp]
  rw [e1, transfere_caixa K S T (intervaloZ ⌊3 * c / lam⌋₊ ×ˢ intervaloZ ⌊2 * c * Y * lam⌋₊)
    hS' hT' x y (fun k k' => (psi1 ((detZ k k' : ℝ) / Y) : ℂ) * stdExp (θ * detZ k k'))]
  have hlim := aresta_limpa2 ⌊3 * c / lam⌋₊ ⌊2 * c * Y * lam⌋₊ hY0 hN hΞ hδ hθ
    (fun k => ∑ v ∈ S, if K v = k then x v else 0)
    (fun k => ∑ v' ∈ T, if K v' = k then y v' else 0)
  rw [norma_transfere K S _ hS' hinjS x, norma_transfere K T _ hT' hinjT y] at hlim
  refine hlim.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact cota_Cbloco hY (by linarith) hl1 hl2 hN hΞ

end H1Lichtman

#print axioms H1Lichtman.longe_de_menor
#print axioms H1Lichtman.caixa_reduzida
#print axioms H1Lichtman.bilinear_bloco
