/-
# O posto de colisão, parte 2: os termos de posto baixo pelos operadores modificados   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3" / "continue até terminar". Para uma floresta φ de restrições, a
  soma Σ_{histórias} peso·termoF(indIg)φ é escrita (ortogonalidade finita, H13ColisaoAbs) como média de
  somas com fases; cada uma é ⟨g₀', K'₀⋯K'_{N−1} g_N⟩ com arestas modificadas só nas operações dos
  endereços envolvidos; as outras arestas ficam intactas (preprint da OpenAI (4.53)–(4.55)).

DEFINIÇÕES
  envolvido φ b  : φ b ≠ none ou algum a tem φ a = some b.
  arestaEnv φ op e : algum endereço envolvido tem op = e + 1.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `termoF_fourier` : valores < Q ⟹ termoF(indIg val)φ = Q^{−n}·Σ_{H : Fin n → Fin Q} ∏_b multE φ H b (val b).
  * `multE_nao_env` : b não envolvido ⟹ multE φ H b v = 1.
  * `soma_peso_fases` : Σ_{histórias} peso·∏_b multE(val b) = Σ_s g₀'(s)·cauda N K' g_N (s), com
        g₀' = g₀·(multiplicadores dos endereços iniciais) e K'_e = K_e·(multiplicadores da aresta e).
  * `cota_posto_baixo` : se ‖K_e‖ ≤ ρ (norma L²(m)) para toda aresta e ‖K_e·χ‖ ≤ ρc para todo
        multiplicador |χ| ≤ 1, então
        ‖Σ_{histórias} peso·termoF(indIg)φ‖² ≤ (Σ_s |g₀|²/m)·norma2 m g_N·∏_e ρ'_e²,
        ρ'_e = ρc se a aresta e tem endereço envolvido, ρ caso contrário.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas; as normas das arestas são provadas nos arquivos seguintes.
-/
import H13ColisaoAbs
import Mathlib.Tactic

open Finset

namespace H1Lichtman

variable {σ Ch : Type*} [Fintype σ] [Fintype Ch]

/-! ## 1. A fórmula de Fourier para `termoF` -/

theorem fatorR_so_H {n : ℕ} (Q : ℕ) (val : Fin n → Option ℕ) (H : Fin n → ℕ) (a : Fin n)
    (o : Option (Fin n)) :
    fatorR Q val H a o = fatorR Q val (Function.update (fun _ => 0) a (H a)) a o := by
  cases o with
  | none => rfl
  | some b => simp [fatorR]

/-- **Fórmula de Fourier**: `termoF(indIg val)φ = Q^{−n}·Σ_H ∏_b multE φ H b (val b)`. -/
theorem termoF_fourier {n Q : ℕ} (hQ : 0 < Q) (φ : Fin n → Option (Fin n))
    (val : Fin n → Option ℕ) (hval : ∀ a p, val a = some p → p < Q) :
    termoF (indIg val) φ
      = (1 / (Q : ℂ) ^ n) * ∑ H : Fin n → Fin Q, ∏ b : Fin n, multE Q φ (fun i => (H i : ℕ)) b (val b) := by
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have h1 : ∀ H : Fin n → Fin Q, ∏ b : Fin n, multE Q φ (fun i => (H i : ℕ)) b (val b)
      = ∏ a : Fin n, fatorR Q val (Function.update (fun _ => 0) a ((H a : Fin Q) : ℕ)) a (φ a) := by
    intro H
    rw [prod_multE]
    refine Finset.prod_congr rfl (fun a _ => ?_)
    rw [fatorR_so_H]
  simp_rw [h1]
  have hps := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin Q)))
      (fun a h => fatorR Q val (Function.update (fun _ => 0) a ((h : Fin Q) : ℕ)) a (φ a))
  rw [Fintype.piFinset_univ] at hps
  rw [← hps]
  simp_rw [soma_fatorR hQ val hval]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp
  unfold termoF
  refine Finset.prod_congr rfl (fun a _ => ?_)
  cases φ a with
  | none => rfl
  | some b => rfl

/-! ## 2. Endereços envolvidos -/

/-- `b` está envolvido em alguma restrição de `φ`. -/
def envolvido {n : ℕ} (φ : Fin n → Option (Fin n)) (b : Fin n) : Prop :=
  φ b ≠ none ∨ ∃ a, φ a = some b

theorem multE_nao_env {n : ℕ} (Q : ℕ) (φ : Fin n → Option (Fin n)) (H : Fin n → ℕ) (b : Fin n)
    (hb : ¬ envolvido φ b) (v : Option ℕ) : multE Q φ H b v = 1 := by
  unfold envolvido at hb
  push Not at hb
  unfold multE
  rw [if_pos hb.1]
  have : Finset.univ.filter (fun a => φ a = some b) = ∅ := by
    ext a; simp [hb.2 a]
  rw [this, Finset.prod_empty, one_mul]

/-! ## 3. Soma com fases = produto de operadores modificados -/

open Classical in
/-- O multiplicador da aresta `e`. -/
noncomputable def multAresta {n : ℕ} (Q : ℕ) (φ : Fin n → Option (Fin n)) (H : Fin n → ℕ)
    (op : Fin n → ℕ) (vA : Fin n → σ → Ch → σ → Option ℕ) (e : ℕ) (s : σ) (c : Ch) (s' : σ) : ℂ :=
  ∏ b ∈ Finset.univ.filter (fun b => op b = e + 1), multE Q φ H b (vA b s c s')

open Classical in
/-- O multiplicador inicial. -/
noncomputable def multIni {n : ℕ} (Q : ℕ) (φ : Fin n → Option (Fin n)) (H : Fin n → ℕ)
    (op : Fin n → ℕ) (vI : Fin n → σ → Option ℕ) (s : σ) : ℂ :=
  ∏ b ∈ Finset.univ.filter (fun b => op b = 0), multE Q φ H b (vI b s)

theorem norm_multAresta_le {n : ℕ} (Q : ℕ) (φ : Fin n → Option (Fin n)) (H : Fin n → ℕ)
    (op : Fin n → ℕ) (vA : Fin n → σ → Ch → σ → Option ℕ) (e : ℕ) (s : σ) (c : Ch) (s' : σ) :
    ‖multAresta Q φ H op vA e s c s'‖ ≤ 1 := by
  unfold multAresta
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun b _ => norm_nonneg _) (fun b _ => norm_multE_le _ _ _ _ _)

theorem norm_multIni_le {n : ℕ} (Q : ℕ) (φ : Fin n → Option (Fin n)) (H : Fin n → ℕ)
    (op : Fin n → ℕ) (vI : Fin n → σ → Option ℕ) (s : σ) : ‖multIni Q φ H op vI s‖ ≤ 1 := by
  unfold multIni
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun b _ => norm_nonneg _) (fun b _ => norm_multE_le _ _ _ _ _)

/-- Uma aresta sem endereço envolvido não é modificada. -/
theorem multAresta_nao_env {n : ℕ} (Q : ℕ) (φ : Fin n → Option (Fin n)) (H : Fin n → ℕ)
    (op : Fin n → ℕ) (vA : Fin n → σ → Ch → σ → Option ℕ) (e : ℕ)
    (he : ∀ b, op b = e + 1 → ¬ envolvido φ b) (s : σ) (c : Ch) (s' : σ) :
    multAresta Q φ H op vA e s c s' = 1 := by
  unfold multAresta
  refine Finset.prod_eq_one (fun b hb => ?_)
  exact multE_nao_env Q φ H b (he b (Finset.mem_filter.mp hb).2) _

/-- O valor numa aresta, para endereços com `op b = e + 1`. -/
theorem valH_aresta {n N : ℕ} (op : Fin n → ℕ) (vI : Fin n → σ → Option ℕ)
    (vA : Fin n → σ → Ch → σ → Option ℕ) (f : Fin (N + 1) → σ) (g : Fin N → Ch) (e : Fin N)
    (b : Fin n) (hb : op b = (e : ℕ) + 1) :
    valH op vI vA f g b = vA b (f e.castSucc) (g e) (f e.succ) := by
  unfold valH
  have h0 : op b ≠ 0 := by omega
  have h1 : op b ≤ N := by omega
  rw [dif_neg h0, dif_pos h1]
  have e1 : (⟨op b - 1, by omega⟩ : Fin (N + 1)) = e.castSucc := by ext; simp; omega
  have e2 : (⟨op b - 1, by omega⟩ : Fin N) = e := by ext; simp; omega
  have e3 : (⟨op b, by omega⟩ : Fin (N + 1)) = e.succ := by ext; simp; omega
  rw [e1, e2, e3]

theorem valH_ini {n N : ℕ} (op : Fin n → ℕ) (vI : Fin n → σ → Option ℕ)
    (vA : Fin n → σ → Ch → σ → Option ℕ) (f : Fin (N + 1) → σ) (g : Fin N → Ch)
    (b : Fin n) (hb : op b = 0) : valH op vI vA f g b = vI b (f 0) := by
  unfold valH; rw [dif_pos hb]

/-- O produto dos multiplicadores por operação. -/
theorem prod_multE_ops {n N : ℕ} (Q : ℕ) (φ : Fin n → Option (Fin n)) (H : Fin n → ℕ)
    (op : Fin n → ℕ) (hop : ∀ b, op b ≤ N) (vI : Fin n → σ → Option ℕ)
    (vA : Fin n → σ → Ch → σ → Option ℕ) (f : Fin (N + 1) → σ) (g : Fin N → Ch) :
    ∏ b : Fin n, multE Q φ H b (valH op vI vA f g b)
      = multIni Q φ H op vI (f 0) *
          ∏ e : Fin N, multAresta Q φ H op vA e (f e.castSucc) (g e) (f e.succ) := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (N + 1)) (g := op)
    (fun b _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hop b)))]
  rw [Finset.prod_range_succ', ← Fin.prod_univ_eq_prod_range
    (fun k => ∏ b ∈ Finset.univ.filter (fun b => op b = k + 1), multE Q φ H b (valH op vI vA f g b)) N]
  rw [mul_comm]
  congr 1
  · unfold multIni
    refine Finset.prod_congr rfl (fun b hb => ?_)
    rw [valH_ini op vI vA f g b (Finset.mem_filter.mp hb).2]
  · refine Finset.prod_congr rfl (fun e _ => ?_)
    unfold multAresta
    refine Finset.prod_congr rfl (fun b hb => ?_)
    rw [valH_aresta op vI vA f g e b (Finset.mem_filter.mp hb).2]

/-- **Soma com fases como produto de operadores modificados**. -/
theorem soma_peso_fases {n N : ℕ} (Q : ℕ) (φ : Fin n → Option (Fin n)) (H : Fin n → ℕ)
    (op : Fin n → ℕ) (hop : ∀ b, op b ≤ N) (vI : Fin n → σ → Option ℕ)
    (vA : Fin n → σ → Ch → σ → Option ℕ) (g0 : σ → ℂ) (K : Fin N → σ → Ch → σ → ℂ)
    (gN : σ → ℂ) :
    ∑ f : Fin (N + 1) → σ, ∑ g : Fin N → Ch,
      pesoH g0 K gN f g * ∏ b : Fin n, multE Q φ H b (valH op vI vA f g b)
      = ∑ s : σ, (g0 s * multIni Q φ H op vI s) *
          cauda N (fun e s c s' => K e s c s' * multAresta Q φ H op vA e s c s') gN s := by
  rw [← expande]
  refine Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun g _ => ?_))
  rw [prod_multE_ops Q φ H op hop vI vA f g]
  unfold pesoH
  rw [Finset.prod_mul_distrib]
  ring

/-! ## 4. A cota de posto baixo -/

open Classical in
/-- **Cota de posto baixo** (em termos das normas das arestas). -/
theorem cota_posto_baixo {n N Q : ℕ} (hQ : 0 < Q) (φ : Fin n → Option (Fin n))
    (op : Fin n → ℕ) (hop : ∀ b, op b ≤ N) (vI : Fin n → σ → Option ℕ)
    (vA : Fin n → σ → Ch → σ → Option ℕ)
    (hvI : ∀ b s p, vI b s = some p → p < Q) (hvA : ∀ b s c s' p, vA b s c s' = some p → p < Q)
    (g0 : σ → ℂ) (K : Fin N → σ → Ch → σ → ℂ) (gN : σ → ℂ) {m : σ → ℝ} (hm : ∀ s, 0 < m s)
    {ρ ρc : ℝ} (hρ : 0 ≤ ρ) (hρc : ρ ≤ ρc)
    (hK : ∀ e u, norma2 m (opK (K e) u) ≤ ρ ^ 2 * norma2 m u)
    (hKc : ∀ e (χ : σ → Ch → σ → ℂ), (∀ s c s', ‖χ s c s'‖ ≤ 1) →
      ∀ u, norma2 m (opK (fun s c s' => K e s c s' * χ s c s') u) ≤ ρc ^ 2 * norma2 m u) :
    ‖∑ f : Fin (N + 1) → σ, ∑ g : Fin N → Ch,
        pesoH g0 K gN f g * termoF (indIg (valH op vI vA f g)) φ‖ ^ 2
      ≤ (∑ s : σ, ‖g0 s‖ ^ 2 / m s) * norma2 m gN *
          ∏ e : Fin N, (if ∃ b, op b = (e : ℕ) + 1 ∧ envolvido φ b then ρc else ρ) ^ 2 := by
  classical
  have hmn : ∀ s, 0 ≤ m s := fun s => (hm s).le
  -- os valores são < Q
  have hval : ∀ (f : Fin (N + 1) → σ) (g : Fin N → Ch) a p,
      valH op vI vA f g a = some p → p < Q := by
    intro f g a p h
    unfold valH at h
    split_ifs at h with h0 h1
    · exact hvI _ _ _ h
    · exact hvA _ _ _ _ _ h
  -- reescreve com Fourier
  have hF : ∀ (f : Fin (N + 1) → σ) (g : Fin N → Ch),
      termoF (indIg (valH op vI vA f g)) φ = (1 / (Q : ℂ) ^ n) * ∑ H : Fin n → Fin Q,
        ∏ b : Fin n, multE Q φ (fun i => (H i : ℕ)) b (valH op vI vA f g b) :=
    fun f g => termoF_fourier hQ φ _ (hval f g)
  simp_rw [hF]
  have hswap : ∑ f : Fin (N + 1) → σ, ∑ g : Fin N → Ch, pesoH g0 K gN f g *
      ((1 / (Q : ℂ) ^ n) * ∑ H : Fin n → Fin Q,
        ∏ b : Fin n, multE Q φ (fun i => (H i : ℕ)) b (valH op vI vA f g b))
      = (1 / (Q : ℂ) ^ n) * ∑ H : Fin n → Fin Q, ∑ f : Fin (N + 1) → σ, ∑ g : Fin N → Ch,
          pesoH g0 K gN f g * ∏ b : Fin n, multE Q φ (fun i => (H i : ℕ)) b (valH op vI vA f g b) := by
    calc _ = ∑ f : Fin (N + 1) → σ, ∑ g : Fin N → Ch, ∑ H : Fin n → Fin Q,
            (1 / (Q : ℂ) ^ n) * (pesoH g0 K gN f g *
              ∏ b : Fin n, multE Q φ (fun i => (H i : ℕ)) b (valH op vI vA f g b)) := by
          refine Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun g _ => ?_))
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun H _ => ?_)
          ring
      _ = ∑ f : Fin (N + 1) → σ, ∑ H : Fin n → Fin Q, ∑ g : Fin N → Ch,
            (1 / (Q : ℂ) ^ n) * (pesoH g0 K gN f g *
              ∏ b : Fin n, multE Q φ (fun i => (H i : ℕ)) b (valH op vI vA f g b)) :=
          Finset.sum_congr rfl (fun f _ => Finset.sum_comm)
      _ = ∑ H : Fin n → Fin Q, ∑ f : Fin (N + 1) → σ, ∑ g : Fin N → Ch,
            (1 / (Q : ℂ) ^ n) * (pesoH g0 K gN f g *
              ∏ b : Fin n, multE Q φ (fun i => (H i : ℕ)) b (valH op vI vA f g b)) :=
          Finset.sum_comm
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun H _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [Finset.mul_sum]
  rw [hswap]
  -- cada termo de frequência
  set B : ℝ := (∑ s : σ, ‖g0 s‖ ^ 2 / m s) * norma2 m gN *
      ∏ e : Fin N, (if ∃ b, op b = (e : ℕ) + 1 ∧ envolvido φ b then ρc else ρ) ^ 2 with hB
  have hterm : ∀ H : Fin n → Fin Q,
      ‖∑ f : Fin (N + 1) → σ, ∑ g : Fin N → Ch,
        pesoH g0 K gN f g * ∏ b : Fin n, multE Q φ (fun i => (H i : ℕ)) b (valH op vI vA f g b)‖ ^ 2
        ≤ B := by
    intro H
    rw [soma_peso_fases Q φ _ op hop vI vA g0 K gN]
    set K' : Fin N → σ → Ch → σ → ℂ := fun e s c s' =>
      K e s c s' * multAresta Q φ (fun i => (H i : ℕ)) op vA e s c s' with hK'
    have h1 := cs_pond hm (fun s => g0 s * multIni Q φ (fun i => (H i : ℕ)) op vI s)
      (cauda N K' gN)
    have h2 : ∑ s : σ, ‖g0 s * multIni Q φ (fun i => (H i : ℕ)) op vI s‖ ^ 2 / m s
        ≤ ∑ s : σ, ‖g0 s‖ ^ 2 / m s := by
      refine Finset.sum_le_sum (fun s _ => ?_)
      apply div_le_div_of_nonneg_right _ (hm s).le
      rw [norm_mul, mul_pow]
      have h0 := norm_nonneg (multIni Q φ (fun i => (H i : ℕ)) op vI s)
      have h1' : ‖multIni Q φ (fun i => (H i : ℕ)) op vI s‖ ^ 2 ≤ 1 :=
        pow_le_one₀ h0 (norm_multIni_le Q φ (fun i => (H i : ℕ)) op vI s)
      calc ‖g0 s‖ ^ 2 * ‖multIni Q φ (fun i => (H i : ℕ)) op vI s‖ ^ 2
          ≤ ‖g0 s‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left h1' (sq_nonneg _)
        _ = ‖g0 s‖ ^ 2 := mul_one _
    have hnK : ∀ e u, norma2 m (opK (K' e) u) ≤
        (if ∃ b, op b = (e : ℕ) + 1 ∧ envolvido φ b then ρc else ρ) ^ 2 * norma2 m u := by
      intro e u
      split_ifs with he
      · exact hKc e _ (fun s c s' => norm_multAresta_le _ _ _ _ _ _ _ _ _) u
      · push Not at he
        have : K' e = K e := by
          funext s c s'
          simp only [hK']
          rw [multAresta_nao_env Q φ _ op vA e (fun b hb => he b hb), mul_one]
        rw [this]
        exact hK e u
    have h3 := cauda_norma hmn N K' _ hnK gN
    have hG0 : 0 ≤ ∑ s : σ, ‖g0 s‖ ^ 2 / m s :=
      Finset.sum_nonneg (fun s _ => div_nonneg (sq_nonneg _) (hm s).le)
    calc ‖∑ s : σ, g0 s * multIni Q φ (fun i => (H i : ℕ)) op vI s * cauda N K' gN s‖ ^ 2
        ≤ (∑ s : σ, ‖g0 s * multIni Q φ (fun i => (H i : ℕ)) op vI s‖ ^ 2 / m s) *
            norma2 m (cauda N K' gN) := h1
      _ ≤ (∑ s : σ, ‖g0 s‖ ^ 2 / m s) *
            ((∏ e : Fin N, (if ∃ b, op b = (e : ℕ) + 1 ∧ envolvido φ b then ρc else ρ) ^ 2) *
              norma2 m gN) :=
          mul_le_mul h2 h3 (norma2_nonneg hmn _) hG0
      _ = B := by rw [hB]; ring
  -- média sobre as frequências
  have hB0 : 0 ≤ B := by
    rw [hB]
    apply mul_nonneg (mul_nonneg _ (norma2_nonneg hmn _))
    · exact Finset.prod_nonneg (fun e _ => sq_nonneg _)
    · exact Finset.sum_nonneg (fun s _ => div_nonneg (sq_nonneg _) (hm s).le)
  have hQn : (0 : ℝ) < (Q : ℝ) ^ n := by positivity
  have hcard : (Finset.univ : Finset (Fin n → Fin Q)).card = Q ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hnorm : ‖(1 / (Q : ℂ) ^ n) * ∑ H : Fin n → Fin Q, ∑ f : Fin (N + 1) → σ, ∑ g : Fin N → Ch,
        pesoH g0 K gN f g * ∏ b : Fin n, multE Q φ (fun i => (H i : ℕ)) b (valH op vI vA f g b)‖
      ≤ Real.sqrt B := by
    rw [norm_mul]
    have e1 : ‖(1 / (Q : ℂ) ^ n)‖ = 1 / (Q : ℝ) ^ n := by
      rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
    rw [e1]
    have h4 : ‖∑ H : Fin n → Fin Q, ∑ f : Fin (N + 1) → σ, ∑ g : Fin N → Ch,
        pesoH g0 K gN f g * ∏ b : Fin n, multE Q φ (fun i => (H i : ℕ)) b (valH op vI vA f g b)‖
        ≤ ∑ _H : Fin n → Fin Q, Real.sqrt B := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun H _ => ?_))
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (hterm H)
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h4
    calc 1 / (Q : ℝ) ^ n * ‖∑ H : Fin n → Fin Q, ∑ f : Fin (N + 1) → σ, ∑ g : Fin N → Ch,
          pesoH g0 K gN f g * ∏ b : Fin n, multE Q φ (fun i => (H i : ℕ)) b (valH op vI vA f g b)‖
        ≤ 1 / (Q : ℝ) ^ n * (((Q ^ n : ℕ) : ℝ) * Real.sqrt B) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = Real.sqrt B := by push_cast; field_simp
  have h5 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [Real.sq_sqrt hB0] at h5
  exact h5

end H1Lichtman

#print axioms H1Lichtman.termoF_fourier
#print axioms H1Lichtman.soma_peso_fases
#print axioms H1Lichtman.cota_posto_baixo
