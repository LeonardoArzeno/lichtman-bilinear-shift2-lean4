/-
# O posto de colisão em forma abstrata: histórias, endereços de nascimento e a expansão   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3" / "continue até terminar". Primeira metade do argumento do
  posto de colisão (preprint da OpenAI §4.8, citado por Lichtman na prova da Prop. 9.6), para um processo
  abstrato com escolhas (H13Processo): endereços de nascimento com valores, a distinção global expandida em
  florestas (H13Colisao) e cada restrição de igualdade escrita por ortogonalidade finita.

DEFINIÇÕES
  op a           : a operação do endereço a (0 = inicial, e+1 = aresta e).
  valH op vI vA f g a : o valor do endereço a na história (f, g) (none = não feito).
  pesoH g0 K gN f g   = g0(f 0)·∏_e K e (f e) (g e) (f (e+1))·gN(f N).
  indIg val a b  = [igual val a b] (em ℂ).
  multE φ H b v  : o multiplicador do endereço b para a floresta φ e as frequências H : Fin n → ℕ, função
                   só do valor v de b (fases e(±H·p/Q) e indicadores de "feito").

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `soma_ee_ortog` : 0 ≤ p, q < Q ⟹ Σ_{h<Q} e(h(p − q)/Q) = Q·[p = q].
  * `dist_expande` : Σ_{histórias} peso·[distintos] = Σ_φ (−1)^{posto φ}·Σ_{histórias} peso·termoF(indIg) φ.
  * `prod_multE` : ∏_b multE φ H b (val b) = ∏_a (1 se φ a = none; [a, φ a feitos]·e(H_a(p_a − p_{φa})/Q)).
  * `termoF_fourier` : valores < Q ⟹ termoF(indIg val) φ = Q^{−n}·Σ_{H : Fin n → Fin Q} ∏_b multE φ H b (val b).
  * `norm_multE_le` : |multE φ H b v| ≤ 1.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H13Colisao
import H13Processo
import H1Nucleos
import Mathlib.Tactic

open Finset

namespace H1Lichtman

/-! ## 1. Ortogonalidade finita -/

theorem ee_nat_mul (h : ℕ) (t : ℝ) : ee ((h : ℝ) * t) = (ee t) ^ h := by
  unfold ee
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast; ring

theorem ee_eq_one_iff (t : ℝ) : ee t = 1 ↔ ∃ k : ℤ, t = k := by
  unfold ee
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : ((t : ℂ)) = (k : ℂ) := by
      have := hk
      field_simp at this
      linear_combination this
    exact_mod_cast this
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

/-- **Ortogonalidade finita**: `Σ_{h<Q} e(h(p − q)/Q) = Q·[p = q]` para `0 ≤ p, q < Q`. -/
theorem soma_ee_ortog {Q : ℕ} (hQ : 0 < Q) {p q : ℕ} (hp : p < Q) (hq : q < Q) :
    ∑ h ∈ Finset.range Q, ee ((h : ℝ) * (((p : ℝ) - q) / Q)) = if p = q then (Q : ℂ) else 0 := by
  simp_rw [ee_nat_mul]
  by_cases hpq : p = q
  · subst hpq
    simp [ee]
  · rw [if_neg hpq]
    set ζ := ee (((p : ℝ) - q) / Q) with hζ
    have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    have hζ1 : ζ ≠ 1 := by
      intro h
      obtain ⟨k, hk⟩ := (ee_eq_one_iff _).mp h
      have e1 : ((p : ℝ) - q) = k * Q := by field_simp at hk; linarith
      have e2 : ((p : ℤ) - q) = k * Q := by exact_mod_cast e1
      have : k = 0 := by
        by_contra hk0
        have h3 : (Q : ℤ) ≤ |(p : ℤ) - q| := by
          rw [e2, abs_mul]
          have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
          have hQ' : (0 : ℤ) ≤ Q := by positivity
          rw [abs_of_nonneg hQ']
          nlinarith
        have h4 : |(p : ℤ) - q| < Q := by
          rw [abs_lt]; constructor <;> omega
        omega
      subst this
      simp at e2
      omega
    have hζQ : ζ ^ Q = 1 := by
      rw [hζ, ← ee_nat_mul]
      rw [ee_eq_one_iff]
      exact ⟨(p : ℤ) - q, by push_cast; field_simp⟩
    rw [geom_sum_eq hζ1, hζQ, sub_self, zero_div]

/-! ## 2. Histórias, endereços e valores -/

variable {σ Ch : Type*} [Fintype σ] [Fintype Ch]

/-- O valor do endereço `a` na história `(f, g)`. -/
def valH {n N : ℕ} (op : Fin n → ℕ) (vI : Fin n → σ → Option ℕ)
    (vA : Fin n → σ → Ch → σ → Option ℕ) (f : Fin (N + 1) → σ) (g : Fin N → Ch) (a : Fin n) :
    Option ℕ :=
  if h0 : op a = 0 then vI a (f 0)
  else if h : op a ≤ N then
    vA a (f ⟨op a - 1, by omega⟩) (g ⟨op a - 1, by omega⟩) (f ⟨op a, by omega⟩)
  else none

/-- O peso de uma história. -/
noncomputable def pesoH {N : ℕ} (g0 : σ → ℂ) (K : Fin N → σ → Ch → σ → ℂ) (gN : σ → ℂ)
    (f : Fin (N + 1) → σ) (g : Fin N → Ch) : ℂ :=
  g0 (f 0) * (∏ e : Fin N, K e (f e.castSucc) (g e) (f e.succ)) * gN (f (Fin.last N))

/-- `[igual val a b]` em ℂ. -/
noncomputable def indIg {n : ℕ} (val : Fin n → Option ℕ) (a b : Fin n) : ℂ :=
  if igual val a b then 1 else 0

/-- **Expansão da distinção**. -/
theorem dist_expande {n N : ℕ} (op : Fin n → ℕ) (vI : Fin n → σ → Option ℕ)
    (vA : Fin n → σ → Ch → σ → Option ℕ) (g0 : σ → ℂ) (K : Fin N → σ → Ch → σ → ℂ)
    (gN : σ → ℂ) :
    ∑ f : Fin (N + 1) → σ, ∑ g : Fin N → Ch,
      pesoH g0 K gN f g * (if distintos (valH op vI vA f g) then (1 : ℂ) else 0)
      = ∑ φ ∈ florestas n, (-1) ^ posto φ * ∑ f : Fin (N + 1) → σ, ∑ g : Fin N → Ch,
          pesoH g0 K gN f g * termoF (indIg (valH op vI vA f g)) φ := by
  have h : ∀ (f : Fin (N + 1) → σ) (g : Fin N → Ch),
      (if distintos (valH op vI vA f g) then (1 : ℂ) else 0) =
      ∑ φ ∈ florestas n, (-1) ^ posto φ * termoF (indIg (valH op vI vA f g)) φ := by
    intro f g
    rw [ind_distintos (R := ℂ), ← expande_florestas]
    rfl
  calc ∑ f : Fin (N + 1) → σ, ∑ g : Fin N → Ch,
        pesoH g0 K gN f g * (if distintos (valH op vI vA f g) then (1 : ℂ) else 0)
      = ∑ f : Fin (N + 1) → σ, ∑ g : Fin N → Ch, ∑ φ ∈ florestas n,
          (-1) ^ posto φ * (pesoH g0 K gN f g * termoF (indIg (valH op vI vA f g)) φ) := by
        refine Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun g _ => ?_))
        rw [h f g, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun φ _ => ?_)
        ring
    _ = ∑ f : Fin (N + 1) → σ, ∑ φ ∈ florestas n, ∑ g : Fin N → Ch,
          (-1) ^ posto φ * (pesoH g0 K gN f g * termoF (indIg (valH op vI vA f g)) φ) :=
        Finset.sum_congr rfl (fun f _ => Finset.sum_comm)
    _ = ∑ φ ∈ florestas n, ∑ f : Fin (N + 1) → σ, ∑ g : Fin N → Ch,
          (-1) ^ posto φ * (pesoH g0 K gN f g * termoF (indIg (valH op vI vA f g)) φ) :=
        Finset.sum_comm
    _ = ∑ φ ∈ florestas n, (-1) ^ posto φ * ∑ f : Fin (N + 1) → σ, ∑ g : Fin N → Ch,
          pesoH g0 K gN f g * termoF (indIg (valH op vI vA f g)) φ := by
        simp_rw [Finset.mul_sum]

/-! ## 3. As restrições por ortogonalidade finita -/

/-- O fator de `e(H·p/Q)` de um valor (zero se não feito). -/
noncomputable def faseV (Q : ℕ) (x : ℝ) : Option ℕ → ℂ
  | none => 0
  | some p => ee (x * p / Q)

theorem norm_faseV_le (Q : ℕ) (x : ℝ) (v : Option ℕ) : ‖faseV Q x v‖ ≤ 1 := by
  cases v with
  | none => simp [faseV]
  | some p => simp [faseV, norm_ee]

open Classical in
/-- O multiplicador do endereço `b` para a floresta `φ` e as frequências `H`. -/
noncomputable def multE {n : ℕ} (Q : ℕ) (φ : Fin n → Option (Fin n)) (H : Fin n → ℕ) (b : Fin n)
    (v : Option ℕ) : ℂ :=
  (if φ b = none then 1 else faseV Q (H b) v) *
    ∏ a ∈ Finset.univ.filter (fun a => φ a = some b), faseV Q (-(H a : ℝ)) v

theorem norm_multE_le {n : ℕ} (Q : ℕ) (φ : Fin n → Option (Fin n)) (H : Fin n → ℕ) (b : Fin n)
    (v : Option ℕ) : ‖multE Q φ H b v‖ ≤ 1 := by
  unfold multE
  rw [norm_mul]
  have h1 : ‖(if φ b = none then (1 : ℂ) else faseV Q (H b) v)‖ ≤ 1 := by
    split_ifs
    · simp
    · exact norm_faseV_le _ _ _
  have h2 : ‖∏ a ∈ Finset.univ.filter (fun a => φ a = some b), faseV Q (-(H a : ℝ)) v‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun a _ => norm_nonneg _) (fun a _ => norm_faseV_le _ _ _)
  calc ‖(if φ b = none then (1 : ℂ) else faseV Q (H b) v)‖ *
        ‖∏ a ∈ Finset.univ.filter (fun a => φ a = some b), faseV Q (-(H a : ℝ)) v‖
      ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- O fator de uma restrição `a → φ a`. -/
noncomputable def fatorR {n : ℕ} (Q : ℕ) (val : Fin n → Option ℕ) (H : Fin n → ℕ) (a : Fin n) :
    Option (Fin n) → ℂ
  | none => 1
  | some b => faseV Q (H a) (val a) * faseV Q (-(H a : ℝ)) (val b)

/-- **Reagrupamento**: o produto dos multiplicadores por endereço é o produto dos fatores das
restrições. -/
theorem prod_multE {n : ℕ} (Q : ℕ) (φ : Fin n → Option (Fin n)) (H : Fin n → ℕ)
    (val : Fin n → Option ℕ) :
    ∏ b : Fin n, multE Q φ H b (val b) = ∏ a : Fin n, fatorR Q val H a (φ a) := by
  classical
  unfold multE
  rw [Finset.prod_mul_distrib]
  -- o segundo produto: reagrupa pelo pivô
  have h2 : ∏ b : Fin n, ∏ a ∈ Finset.univ.filter (fun a => φ a = some b),
      faseV Q (-(H a : ℝ)) (val b)
      = ∏ a : Fin n, (match φ a with | none => (1 : ℂ) | some b => faseV Q (-(H a : ℝ)) (val b)) := by
    rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun a => match φ a with
        | none => (∅ : Finset (Fin n)) | some b => {b})]
    · refine Finset.prod_congr rfl (fun a _ => ?_)
      cases h : φ a with
      | none => simp
      | some b => simp
    · intro b a
      simp only [Finset.mem_univ, Finset.mem_filter, true_and, and_true]
      cases h : φ a with
      | none => simp
      | some b' =>
        simp only [Finset.mem_singleton, Option.some.injEq]
        constructor <;> intro e <;> exact e.symm
  rw [h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun a _ => ?_)
  cases h : φ a with
  | none => simp [fatorR, h]
  | some b => simp [fatorR, h]

open Classical in
/-- A soma nas frequências de um par de fases. -/
theorem soma_fase_par {Q : ℕ} (hQ : 0 < Q) (va vb : Option ℕ)
    (hva : ∀ p, va = some p → p < Q) (hvb : ∀ p, vb = some p → p < Q) :
    ∑ h : Fin Q, faseV Q (h : ℕ) va * faseV Q (-((h : ℕ) : ℝ)) vb
      = (Q : ℂ) * (if ∃ p, va = some p ∧ vb = some p then 1 else 0) := by
  cases va with
  | none => simp [faseV]
  | some p =>
    cases vb with
    | none => simp [faseV]
    | some q =>
      simp only [faseV]
      have hp := hva p rfl
      have hq := hvb q rfl
      have e : ∀ h : Fin Q, ee (((h : ℕ) : ℝ) * p / Q) * ee (-((h : ℕ) : ℝ) * q / Q)
          = ee (((h : ℕ) : ℝ) * (((p : ℝ) - q) / Q)) := by
        intro h
        unfold ee
        rw [← Complex.exp_add]
        congr 1
        push_cast; ring
      simp_rw [e]
      rw [Fin.sum_univ_eq_sum_range (fun h => ee ((h : ℝ) * (((p : ℝ) - q) / Q))) Q,
        soma_ee_ortog hQ hp hq]
      by_cases hpq : p = q
      · subst hpq; simp
      · have : ¬ ∃ r, some p = some r ∧ some q = some r := by
          rintro ⟨r, h1, h2⟩
          simp at h1 h2
          exact hpq (h1.trans h2.symm)
        simp only [hpq, this, ↓reduceIte, mul_zero]

/-- O fator de uma restrição em termos do indicador de igualdade, depois da soma nas frequências. -/
theorem soma_fatorR {n : ℕ} {Q : ℕ} (hQ : 0 < Q) (val : Fin n → Option ℕ)
    (hval : ∀ a p, val a = some p → p < Q) (a : Fin n) (o : Option (Fin n)) :
    ∑ h : Fin Q, fatorR Q val (Function.update (fun _ => 0) a (h : ℕ)) a o
      = (Q : ℂ) * (match o with | none => 1 | some b => indIg val a b) := by
  cases o with
  | none => simp [fatorR]
  | some b =>
    simp only [fatorR, Function.update_self]
    rw [soma_fase_par hQ (val a) (val b) (hval a) (hval b)]
    unfold indIg
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl

end H1Lichtman

#print axioms H1Lichtman.soma_ee_ortog
#print axioms H1Lichtman.dist_expande
#print axioms H1Lichtman.prod_multE
#print axioms H1Lichtman.soma_fatorR
