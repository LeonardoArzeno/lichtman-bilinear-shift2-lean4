/-
# Coordenadas relativas de um passeio e o parâmetro transportado   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue ate terminar". Primeira peça do item (d) da etapa 1.3 (média nas
  bases, Lichtman Prop. 10.2): em relação a uma base primitiva v = (x, y), cada vetor do passeio é
  G(v)·w com G(v) = (x x₀; y y₀) de determinante −1. As retas, os determinantes e os testes de bom
  estado passam a depender de v só por (x, y, r_v).

DEFINIÇÕES
  gV v w      = (x·w₁ + x₀·w₂, y·w₁ + y₀·w₂)  (a matriz G(v) aplicada a w ∈ ℤ²).
  relV v v'   = (w1R v v', w2R v v')  (a inversa).
  detZ w w'   = w₁·w₂' − w₂·w₁'  (a definição de H13Determinante).
  tauR r w    = w₁ + r·w₂.
  mobR w ŵ r  = tauR r ŵ / tauR r w  (a transformação de Möbius).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado; x ≥ 1, mdc(x, y) = 1)
  * `gV_relV`, `relV_gV` : G(v) e relV são inversas.
  * `detZ_gV`, `detN_relV` : det(G w, G w') = −det(w, w')  (as retas mod p ficam p | det(w, w')).
  * `x_tau` : x(G w) = x·τ_r(w);  `y_tau` : y(G w) = y·τ_r(w) − w₂/x  (r = r_v).
  * `existe_compl` : w primitivo ⟹ existe ŵ com det(w, ŵ) = 1.
  * `rV_gV` : det(w, ŵ) = 1 e v' = G(v)w primitivo ⟹ r_{v'} = M(r_v) + n, n ∈ ℤ.
  * `mobR_sub` : M(r') − M(r) = (r' − r)/(τ_r(w)·τ_{r'}(w)).
  * `teste1_add_int`, `teste2_add_int`, `bomR_add_int` : os testes (9.15)–(9.16) têm período 1 em r.
  * `bomL_gV` : bomL(G(v)w, t) ⟺ bomR(t, M(r_v)).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados (x ≥ 1, primitividade, det(w, ŵ) = 1).

DE ONDE VÊM AS HIPÓTESES
  * Lichtman (10.1) e a prova da Prop. 10.2 (coordenadas relativas, r_{Gw} ≡ τ(ŵ)/τ(w) mod 1).
-/
import H13Relativo
import H13BomEstado
import H13Determinante
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. A matriz `G(v)` e a inversa -/

/-- `G(v)·w = (x·w₁ + x₀·w₂, y·w₁ + y₀·w₂)`. -/
noncomputable def gV (v : ℕ × ℕ) (w : ℤ × ℤ) : ℤ × ℤ :=
  ((v.1 : ℤ) * w.1 + (x0V v : ℤ) * w.2, (v.2 : ℤ) * w.1 + y0V v * w.2)

/-- As coordenadas relativas de `v'` em relação a `v`. -/
noncomputable def relV (v v' : ℕ × ℕ) : ℤ × ℤ := (w1R v v', w2R v v')

-- `detZ w w' = w₁·w₂' − w₂·w₁'` vem de H13Determinante.

/-- `τ_r(w) = w₁ + r·w₂`. -/
def tauR (r : ℝ) (w : ℤ × ℤ) : ℝ := (w.1 : ℝ) + r * w.2

/-- A transformação de Möbius `M(r) = τ_r(ŵ)/τ_r(w)`. -/
noncomputable def mobR (w wh : ℤ × ℤ) (r : ℝ) : ℝ := tauR r wh / tauR r w

section Rel

variable {v : ℕ × ℕ} (hx : 1 ≤ v.1) (hcop : Nat.Coprime v.1 v.2)

include hx hcop in
theorem gV_relV (v' : ℕ × ℕ) : gV v (relV v v') = ((v'.1 : ℤ), (v'.2 : ℤ)) := by
  unfold gV relV
  rw [← x_rel hx hcop v', ← y_rel hx hcop v']

include hx hcop in
theorem relV_gV {w : ℤ × ℤ} {v' : ℕ × ℕ} (h1 : (v'.1 : ℤ) = (gV v w).1)
    (h2 : (v'.2 : ℤ) = (gV v w).2) : relV v v' = w := by
  have e := y0V_spec hx hcop
  unfold relV w1R w2R
  unfold gV at h1 h2
  simp only at h1 h2
  rw [h1, h2]
  refine Prod.ext ?_ ?_
  · simp only
    linear_combination (-w.1) * e
  · simp only
    linear_combination (-w.2) * e

include hx hcop in
/-- O determinante relativo: `det(G w, G w') = −det(w, w')`. -/
theorem detZ_gV (w w' : ℤ × ℤ) :
    (gV v w).1 * (gV v w').2 - (gV v w).2 * (gV v w').1 = -detZ w w' := by
  have e := y0V_spec hx hcop
  unfold gV detZ
  simp only
  linear_combination (w.1 * w'.2 - w.2 * w'.1) * e

include hx hcop in
theorem detN_relV (v' v'' : ℕ × ℕ) : detN v' v'' = -detZ (relV v v') (relV v v'') := by
  have h := detZ_gV hx hcop (relV v v') (relV v v'')
  rw [gV_relV hx hcop v', gV_relV hx hcop v''] at h
  unfold detN
  simpa using h

include hx hcop in
/-- `x' = x·τ_r(w)` com `r = r_v`. -/
theorem x_tau (w : ℤ × ℤ) : ((gV v w).1 : ℝ) = (v.1 : ℝ) * tauR (rV v) w := by
  have hx0 : (0 : ℝ) < v.1 := by exact_mod_cast hx
  unfold gV tauR
  rw [rV_eq]
  push_cast
  field_simp

include hx hcop in
/-- `y' = y·τ_r(w) − w₂/x` com `r = r_v`. -/
theorem y_tau (w : ℤ × ℤ) :
    ((gV v w).2 : ℝ) = (v.2 : ℝ) * tauR (rV v) w - (w.2 : ℝ) / v.1 := by
  have hx0 : (0 : ℝ) < v.1 := by exact_mod_cast hx
  have e := y0V_spec hx hcop
  have e' : (v.1 : ℝ) * (y0V v : ℝ) = (v.2 : ℝ) * (x0V v : ℝ) - 1 := by exact_mod_cast e
  unfold gV tauR
  rw [rV_eq]
  push_cast
  field_simp
  linear_combination (w.2 : ℝ) * e'

/-- Um completamento `ŵ` com `det(w, ŵ) = 1` para `w` primitivo. -/
theorem existe_compl {w : ℤ × ℤ} (h : Int.gcd w.1 w.2 = 1) : ∃ wh : ℤ × ℤ, detZ w wh = 1 := by
  refine ⟨(-(Int.gcdB w.1 w.2), Int.gcdA w.1 w.2), ?_⟩
  have e := Int.gcd_eq_gcd_ab w.1 w.2
  rw [h] at e
  unfold detZ
  simp only
  linear_combination -e

include hx hcop in
/-- **O parâmetro transportado**: se `det(w, ŵ) = 1` e `v' = G(v)·w`, então
`r_{v'} ≡ τ_r(ŵ)/τ_r(w) (mod 1)`, `r = r_v`. -/
theorem rV_gV {w wh : ℤ × ℤ} (hd : detZ w wh = 1) {v' : ℕ × ℕ} (hx' : 1 ≤ v'.1)
    (hcop' : Nat.Coprime v'.1 v'.2) (h1 : (v'.1 : ℤ) = (gV v w).1) (h2 : (v'.2 : ℤ) = (gV v w).2) :
    ∃ n : ℤ, rV v' = mobR w wh (rV v) + n := by
  have hdet := detZ_gV hx hcop w wh
  rw [hd, ← h1, ← h2] at hdet
  -- y'·X̂ ≡ 1 e y'·x₀' ≡ 1 (mod x')
  have hinv := x0V_inv hx' hcop'
  have hdvd : (v'.1 : ℤ) ∣ (v'.2 : ℤ) * ((gV v wh).1 - (x0V v' : ℤ)) := by
    have : (v'.2 : ℤ) * ((gV v wh).1 - (x0V v' : ℤ)) =
        (v'.1 : ℤ) * (gV v wh).2 + 1 - ((v'.2 : ℤ) * (x0V v' : ℤ)) := by
      linear_combination (-1 : ℤ) * hdet
    rw [this]
    have h3 : (v'.1 : ℤ) ∣ (v'.1 : ℤ) * (gV v wh).2 := dvd_mul_right _ _
    have := dvd_sub h3 hinv
    convert this using 1; ring
  have hcz : IsCoprime (v'.1 : ℤ) (v'.2 : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop'
  obtain ⟨n', hn'⟩ := hcz.dvd_of_dvd_mul_left hdvd
  refine ⟨-n', ?_⟩
  have hx0 : (0 : ℝ) < v.1 := by exact_mod_cast hx
  have hx0' : (0 : ℝ) < v'.1 := by exact_mod_cast hx'
  have ex : ((v'.1 : ℤ) : ℝ) = (v.1 : ℝ) * tauR (rV v) w := by rw [h1]; exact x_tau hx hcop w
  have exh : (((gV v wh).1 : ℤ) : ℝ) = (v.1 : ℝ) * tauR (rV v) wh := x_tau hx hcop wh
  have hn'' : (((gV v wh).1 : ℤ) : ℝ) - (x0V v' : ℝ) = (v'.1 : ℝ) * n' := by exact_mod_cast hn'
  have htau : tauR (rV v) w ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at ex
    push_cast at ex
    linarith
  unfold mobR
  rw [rV_eq]
  push_cast at ex
  have hxv : (x0V v' : ℝ) = (v.1 : ℝ) * tauR (rV v) wh - (v'.1 : ℝ) * n' := by linarith
  rw [hxv, ex]
  field_simp
  push_cast
  ring

end Rel

/-- **A diferença de Möbius**: `M(r') − M(r) = (r' − r)/(τ_r(w)·τ_{r'}(w))` se `det(w, ŵ) = 1`. -/
theorem mobR_sub {w wh : ℤ × ℤ} (hd : detZ w wh = 1) {r r' : ℝ} (h : tauR r w ≠ 0)
    (h' : tauR r' w ≠ 0) :
    mobR w wh r' - mobR w wh r = (r' - r) / (tauR r w * tauR r' w) := by
  have hd' : (w.1 : ℝ) * wh.2 - (w.2 : ℝ) * wh.1 = 1 := by
    unfold detZ at hd; exact_mod_cast hd
  unfold mobR
  rw [div_sub_div _ _ h' h]
  unfold tauR at h h' ⊢
  field_simp
  linear_combination (r' - r) * hd'

/-! ## 2. Periodicidade dos testes -/

namespace DadosOp

variable {O : DadosOp}

theorem teste1_add_int (t : O.J → Fin (O.nA + 1) → ℕ) (ρ : ℝ) (n : ℤ) :
    O.teste1 t (ρ + n) ↔ O.teste1 t ρ := by
  unfold teste1
  constructor
  · intro h l m hm1 hm2 k
    have := h l m hm1 hm2 (k + (m : ℤ) * (prodTup (dPos t l) : ℤ) * n)
    convert this using 2
    push_cast; ring
  · intro h l m hm1 hm2 k
    have := h l m hm1 hm2 (k - (m : ℤ) * (prodTup (dPos t l) : ℤ) * n)
    convert this using 2
    push_cast; ring

theorem TfRuim_add_int (I : Finset ℕ) (t : O.J → Fin (O.nA + 1) → ℕ) (ρ : ℝ) (n : ℤ)
    (tf : (O.J \ I : Finset ℕ) → ℕ) :
    O.TfRuim I t (ρ + n) tf ↔ O.TfRuim I t ρ tf := by
  unfold TfRuim
  constructor
  · rintro ⟨l, l', Z, hZ, Z', hZ', hne, k, hk⟩
    refine ⟨l, l', Z, hZ, Z', hZ', hne, k - ((((prodTup (dPos t l) * Z : ℕ) : ℤ) -
      ((prodTup (dPos t l') * Z' : ℕ) : ℤ)) * ((∏ i : (O.J \ I : Finset ℕ), tf i : ℕ) : ℤ) * n), ?_⟩
    convert hk using 2
    push_cast; ring
  · rintro ⟨l, l', Z, hZ, Z', hZ', hne, k, hk⟩
    refine ⟨l, l', Z, hZ, Z', hZ', hne, k + ((((prodTup (dPos t l) * Z : ℕ) : ℤ) -
      ((prodTup (dPos t l') * Z' : ℕ) : ℤ)) * ((∏ i : (O.J \ I : Finset ℕ), tf i : ℕ) : ℤ) * n), ?_⟩
    convert hk using 2
    push_cast; ring

theorem teste2_add_int (t : O.J → Fin (O.nA + 1) → ℕ) (ρ : ℝ) (n : ℤ) :
    O.teste2 t (ρ + n) ↔ O.teste2 t ρ := by
  classical
  unfold teste2
  simp_rw [O.TfRuim_add_int]

theorem bomR_add_int (t : O.J → Fin (O.nA + 1) → ℕ) (ρ : ℝ) (n : ℤ) :
    O.bomR t (ρ + n) ↔ O.bomR t ρ := by
  unfold bomR
  rw [O.teste1_add_int, O.teste2_add_int]

/-- **O bom estado em coordenadas relativas**: `bomL(G(v)w, t) ⟺ bomR(t, M(r_v))`. -/
theorem bomL_gV {v : ℕ × ℕ} (hx : 1 ≤ v.1) (hcop : Nat.Coprime v.1 v.2) {w wh : ℤ × ℤ}
    (hd : detZ w wh = 1) {v' : ℕ × ℕ} (hx' : 1 ≤ v'.1) (hcop' : Nat.Coprime v'.1 v'.2)
    (h1 : (v'.1 : ℤ) = (gV v w).1) (h2 : (v'.2 : ℤ) = (gV v w).2) (t : O.J → Fin (O.nA + 1) → ℕ) :
    O.bomL (v', t) ↔ O.bomR t (mobR w wh (rV v)) := by
  obtain ⟨n, hn⟩ := rV_gV hx hcop hd hx' hcop' h1 h2
  unfold bomL
  rw [hn, O.bomR_add_int]

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.rV_gV
#print axioms H1Lichtman.DadosOp.bomL_gV
#print axioms H1Lichtman.mobR_sub
#print axioms H1Lichtman.detN_relV
#print axioms H1Lichtman.y_tau
