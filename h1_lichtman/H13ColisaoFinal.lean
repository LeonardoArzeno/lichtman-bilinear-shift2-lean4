/-
# O posto de colisão, parte 4: a cota final da soma com nascimentos distintos   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3" / "continue até terminar". Junta a expansão da distinção
  (H13ColisaoAbs), a cota de posto baixo (H13ColisaoBaixo) e a de posto alto (H13ColisaoAlto): é a
  restauração da distinção global dos nascimentos do preprint da OpenAI (4.43)–(4.55), em forma
  abstrata, com a fórmula de produto de H13Colisao no lugar da identidade de Möbius (4.44).

DEFINIÇÕES
  nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `card_inv_le`, `card_env_le` : #{endereços envolvidos} ≤ 2·posto φ; #{arestas com endereço
    envolvido} ≤ 2·posto φ.
  * `prod_ite_le` : ∏_e (ρc se P(e), ρ senão) ≤ ρc^{2r}·ρ^{N−2r} se #P ≤ 2r ≤ N e 0 ≤ ρ ≤ ρc.
  * `norm_termoF_indIg` : |termoF(indIg)| = termoF(indIgR).
  * `cota_colisao` : para um processo com escolhas (pesos g₀, K_e, g_N) e endereços de nascimento
    (iniciais e por aresta, em ordem cronológica, distintos dentro da mesma operação, valores < Q):
        ‖Σ_{histórias} peso·[nascimentos distintos]‖
          ≤ Σ_{r<r₀} 3n^{2r}·√(G·Gf)·ρc^{2r}·ρ^{N−2r} + Σ_{r₀≤r≤n} 3n^{2r}·G₀·R^N·Δ^r·Γ,
    se ‖K_e‖ ≤ ρ e ‖K_e·χ‖ ≤ ρc (|χ| ≤ 1) na norma L²(m), G = Σ|g₀|²/m, Gf = norma2 m g_N,
    Σ|g₀| ≤ G₀, |g_N| ≤ Γ, 2r₀ ≤ N, e Σ_{s',c}|K_e(s,c,s')|·∏_{a∈A}[valor de a = q_a] ≤ R·Δ^{|A|}.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas; para o operador de Lichtman as cotas das arestas são provadas à parte.
-/
import H13ColisaoAlto
import Mathlib.Tactic

open Finset

namespace H1Lichtman

variable {σ Ch : Type*} [Fintype σ] [Fintype Ch]

/-! ## 1. Contagens -/

open Classical in
theorem card_inv_le {n : ℕ} (φ : Fin n → Option (Fin n)) :
    (Finset.univ.filter (fun b => envolvido φ b)).card ≤ 2 * posto φ := by
  set Dm := Finset.univ.filter (fun a : Fin n => φ a ≠ none) with hDm
  have hsub : Finset.univ.filter (fun b => envolvido φ b) ⊆
      Dm ∪ Dm.image (fun a => (φ a).getD a) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rcases hb with h | ⟨a, ha⟩
    · exact Finset.mem_union_left _ (by simp [hDm, h])
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨a, by simp [hDm, ha], by simp [ha]⟩
  have h2 := Finset.card_image_le (s := Dm) (f := fun a => (φ a).getD a)
  calc _ ≤ (Dm ∪ Dm.image (fun a => (φ a).getD a)).card := Finset.card_le_card hsub
    _ ≤ Dm.card + (Dm.image (fun a => (φ a).getD a)).card := Finset.card_union_le _ _
    _ ≤ Dm.card + Dm.card := by omega
    _ = 2 * posto φ := by unfold posto; rw [← hDm]; ring

open Classical in
/-- `#{arestas com endereço envolvido} ≤ 2·posto φ`. -/
theorem card_env_le {n N : ℕ} (op : Fin n → ℕ) (φ : Fin n → Option (Fin n)) :
    (Finset.univ.filter (fun e : Fin N => ∃ b, op b = (e : ℕ) + 1 ∧ envolvido φ b)).card
      ≤ 2 * posto φ := by
  set E := Finset.univ.filter (fun e : Fin N => ∃ b, op b = (e : ℕ) + 1 ∧ envolvido φ b) with hE
  set Inv := Finset.univ.filter (fun b => envolvido φ b) with hInv
  have h1 : E.card ≤ (Inv.image (fun b => op b - 1)).card := by
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx
    obtain ⟨e, he, rfl⟩ := hx
    obtain ⟨b, hb1, hb2⟩ := (Finset.mem_filter.mp he).2
    exact Finset.mem_image.mpr ⟨b, by simp [hInv, hb2], by omega⟩
  calc E.card ≤ (Inv.image (fun b => op b - 1)).card := h1
    _ ≤ Inv.card := Finset.card_image_le
    _ ≤ 2 * posto φ := card_inv_le φ

theorem prod_ite_le {N : ℕ} (P : Fin N → Prop) [DecidablePred P] {ρ ρc : ℝ} (hρ : 0 ≤ ρ)
    (hρc : ρ ≤ ρc) {r : ℕ} (hP : (Finset.univ.filter P).card ≤ 2 * r) (hr : 2 * r ≤ N) :
    ∏ e : Fin N, (if P e then ρc else ρ) ≤ ρc ^ (2 * r) * ρ ^ (N - 2 * r) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  set k := (Finset.univ.filter P).card with hk
  have hk2 : (Finset.univ.filter (fun e => ¬ P e)).card = N - k := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N))) P
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [hk2]
  have hρc0 : 0 ≤ ρc := hρ.trans hρc
  have e1 : N - k = (2 * r - k) + (N - 2 * r) := by omega
  have e2 : 2 * r = k + (2 * r - k) := by omega
  calc ρc ^ k * ρ ^ (N - k) = ρc ^ k * (ρ ^ (2 * r - k) * ρ ^ (N - 2 * r)) := by
        rw [e1, pow_add]
    _ ≤ ρc ^ k * (ρc ^ (2 * r - k) * ρ ^ (N - 2 * r)) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hρc0 _)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ hρc _) (pow_nonneg hρ _)
    _ = ρc ^ (2 * r) * ρ ^ (N - 2 * r) := by
        rw [← mul_assoc, ← pow_add, ← e2]

theorem posto_le {n : ℕ} (φ : Fin n → Option (Fin n)) : posto φ ≤ n := by
  unfold posto
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by rw [Finset.card_univ, Fintype.card_fin]

theorem norm_termoF_indIg {n : ℕ} (val : Fin n → Option ℕ) (φ : Fin n → Option (Fin n)) :
    ‖termoF (indIg val) φ‖ = termoF (indIgR val) φ := by
  unfold termoF
  rw [norm_prod]
  refine Finset.prod_congr rfl (fun a _ => ?_)
  cases φ a with
  | none => simp [fatorF]
  | some b =>
    simp only [fatorF, indIg, indIgR]
    split_ifs <;> simp

/-! ## 2. A cota final -/

open Classical in
/-- **Cota do posto de colisão**. -/
theorem cota_colisao {n N Q : ℕ} (hQ : 0 < Q) (hn : 1 ≤ n) (op : Fin n → ℕ) (hop : ∀ b, op b ≤ N)
    (hmono : ∀ a b : Fin n, b < a → op b ≤ op a)
    (vI : Fin n → σ → Option ℕ) (vA : Fin n → σ → Ch → σ → Option ℕ)
    (hvI : ∀ b s p, vI b s = some p → p < Q) (hvA : ∀ b s c s' p, vA b s c s' = some p → p < Q)
    (hdI : ∀ a b : Fin n, a ≠ b → op a = 0 → op b = 0 → ∀ s p, vI a s = some p → vI b s ≠ some p)
    (hdA : ∀ a b : Fin n, a ≠ b → op a = op b → 0 < op a →
      ∀ s c s' p, vA a s c s' = some p → vA b s c s' ≠ some p)
    (g0 : σ → ℂ) (K : Fin N → σ → Ch → σ → ℂ) (gN : σ → ℂ) {m : σ → ℝ} (hm : ∀ s, 0 < m s)
    {ρ ρc : ℝ} (hρ : 0 ≤ ρ) (hρc : ρ ≤ ρc)
    (hK : ∀ e u, norma2 m (opK (K e) u) ≤ ρ ^ 2 * norma2 m u)
    (hKc : ∀ e (χ : σ → Ch → σ → ℂ), (∀ s c s', ‖χ s c s'‖ ≤ 1) →
      ∀ u, norma2 m (opK (fun s c s' => K e s c s' * χ s c s') u) ≤ ρc ^ 2 * norma2 m u)
    {Γ G0 Rr Δ : ℝ} (hΓ : 0 ≤ Γ) (hgN : ∀ s, ‖gN s‖ ≤ Γ) (hG0 : ∑ s : σ, ‖g0 s‖ ≤ G0)
    (hΔ : 0 ≤ Δ) (hR : 0 ≤ Rr)
    (hAr : ∀ (e : Fin N) (s : σ) (A : Finset (Fin n)) (q : Fin n → ℕ),
      (∀ a ∈ A, op a = (e : ℕ) + 1) →
      ∑ s' : σ, ∑ c : Ch, ‖K e s c s'‖ * ∏ a ∈ A, (if vA a s c s' = some (q a) then (1 : ℝ) else 0)
        ≤ Rr * Δ ^ A.card)
    (r₀ : ℕ) (hr₀ : 2 * r₀ ≤ N) :
    ‖∑ f : Fin (N + 1) → σ, ∑ g : Fin N → Ch,
        pesoH g0 K gN f g * (if distintos (valH op vI vA f g) then (1 : ℂ) else 0)‖
      ≤ ∑ r ∈ Finset.range r₀, 3 * (n : ℝ) ^ (2 * r) *
            (Real.sqrt ((∑ s : σ, ‖g0 s‖ ^ 2 / m s) * norma2 m gN) * (ρc ^ (2 * r) * ρ ^ (N - 2 * r)))
        + ∑ r ∈ Finset.Icc r₀ n, 3 * (n : ℝ) ^ (2 * r) * (G0 * Rr ^ N * Δ ^ r * Γ) := by
  have hmn : ∀ s, 0 ≤ m s := fun s => (hm s).le
  set Gs : ℝ := Real.sqrt ((∑ s : σ, ‖g0 s‖ ^ 2 / m s) * norma2 m gN) with hGs
  have hGs0 : 0 ≤ Gs := Real.sqrt_nonneg _
  have hρc0 : 0 ≤ ρc := hρ.trans hρc
  have hG00 : 0 ≤ G0 := (Finset.sum_nonneg (fun s _ => norm_nonneg _)).trans hG0
  -- a cota por posto
  set B : ℕ → ℝ := fun r => if r < r₀ then Gs * (ρc ^ (2 * r) * ρ ^ (N - 2 * r))
    else G0 * Rr ^ N * Δ ^ r * Γ with hB
  have hB0 : ∀ r, 0 ≤ B r := by
    intro r; rw [hB]; dsimp only
    split_ifs
    · have := pow_nonneg hρc0 (2 * r); have := pow_nonneg hρ (N - 2 * r); positivity
    · have := pow_nonneg hΔ r; have := pow_nonneg hR N; positivity
  set S : (Fin n → Option (Fin n)) → ℂ := fun φ => ∑ f : Fin (N + 1) → σ, ∑ g : Fin N → Ch,
    pesoH g0 K gN f g * termoF (indIg (valH op vI vA f g)) φ with hS
  have hcada : ∀ φ ∈ florestas n, ‖S φ‖ ≤ B (posto φ) := by
    intro φ hφ
    have hpiv : ∀ a b, φ a = some b → b < a := by
      intro a b h
      unfold florestas at hφ
      have := (Fintype.mem_piFinset.mp hφ) a
      rw [h] at this
      simpa using this
    by_cases hr : posto φ < r₀
    · rw [hB]; dsimp only; rw [if_pos hr]
      have h1 := cota_posto_baixo hQ φ op hop vI vA hvI hvA g0 K gN hm hρ hρc hK hKc
      have hprod := prod_ite_le (fun e : Fin N => ∃ b, op b = (e : ℕ) + 1 ∧ envolvido φ b) hρ hρc
        (card_env_le op φ) (by omega)
      have hp0 : 0 ≤ ∏ e : Fin N, (if ∃ b, op b = (e : ℕ) + 1 ∧ envolvido φ b then ρc else ρ) :=
        Finset.prod_nonneg (fun e _ => by split_ifs <;> assumption)
      have h2 : ∏ e : Fin N, (if ∃ b, op b = (e : ℕ) + 1 ∧ envolvido φ b then ρc else ρ) ^ 2
          = (∏ e : Fin N, (if ∃ b, op b = (e : ℕ) + 1 ∧ envolvido φ b then ρc else ρ)) ^ 2 := by
        rw [Finset.prod_pow]
      rw [h2] at h1
      have hG : 0 ≤ (∑ s : σ, ‖g0 s‖ ^ 2 / m s) * norma2 m gN :=
        mul_nonneg (Finset.sum_nonneg (fun s _ => div_nonneg (sq_nonneg _) (hm s).le))
          (norma2_nonneg hmn _)
      have h3 : ‖S φ‖ ≤ Gs * ∏ e : Fin N, (if ∃ b, op b = (e : ℕ) + 1 ∧ envolvido φ b then ρc else ρ) := by
        rw [← Real.sqrt_sq (norm_nonneg (S φ)), hGs,
          ← Real.sqrt_sq hp0, ← Real.sqrt_mul hG]
        exact Real.sqrt_le_sqrt (by rw [hS]; linarith [h1])
      calc ‖S φ‖ ≤ Gs * ∏ e : Fin N, (if ∃ b, op b = (e : ℕ) + 1 ∧ envolvido φ b then ρc else ρ) := h3
        _ ≤ Gs * (ρc ^ (2 * posto φ) * ρ ^ (N - 2 * posto φ)) := mul_le_mul_of_nonneg_left hprod hGs0
    · rw [hB]; dsimp only; rw [if_neg hr]
      have h1 : ‖S φ‖ ≤ ∑ f : Fin (N + 1) → σ, ∑ g : Fin N → Ch,
          ‖g0 (f 0)‖ * (∏ e : Fin N, ‖K e (f e.castSucc) (g e) (f e.succ)‖) * ‖gN (f (Fin.last N))‖ *
            termoF (indIgR (valH op vI vA f g)) φ := by
        rw [hS]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun f _ => ?_))
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun g _ => ?_)))
        unfold pesoH
        rw [norm_mul, norm_mul, norm_mul, norm_prod, norm_termoF_indIg]
      have h2 := cota_posto_alto N op vI vA φ hpiv hmono hdI hdA (fun s => ‖g0 s‖)
        (fun s => norm_nonneg _) (fun e s c s' => ‖K e s c s'‖) (fun e s c s' => norm_nonneg _)
        (fun s => ‖gN s‖) (fun s => norm_nonneg _) hΓ hgN hG0 hΔ hR hAr
      exact h1.trans h2
  -- soma sobre as florestas
  have hdist := dist_expande op vI vA g0 K gN
  rw [hdist]
  calc ‖∑ φ ∈ florestas n, (-1) ^ posto φ * S φ‖
      ≤ ∑ φ ∈ florestas n, ‖(-1 : ℂ) ^ posto φ * S φ‖ := norm_sum_le _ _
    _ = ∑ φ ∈ florestas n, ‖S φ‖ := by
        refine Finset.sum_congr rfl (fun φ _ => ?_)
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    _ ≤ ∑ φ ∈ florestas n, B (posto φ) := Finset.sum_le_sum hcada
    _ = ∑ r ∈ Finset.range (n + 1), ∑ φ ∈ (florestas n).filter (fun φ => posto φ = r), B (posto φ) := by
        rw [Finset.sum_fiberwise_of_maps_to]
        intro φ _
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (posto_le φ))
    _ = ∑ r ∈ Finset.range (n + 1), (((florestas n).filter (fun φ => posto φ = r)).card : ℝ) * B r := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.sum_congr rfl (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]),
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ Finset.range (n + 1), 3 * (n : ℝ) ^ (2 * r) * B r := by
        refine Finset.sum_le_sum (fun r _ => ?_)
        exact mul_le_mul_of_nonneg_right (conta_posto hn r) (hB0 r)
    _ = ∑ r ∈ (Finset.range (n + 1)).filter (fun r => r < r₀), 3 * (n : ℝ) ^ (2 * r) * B r +
          ∑ r ∈ (Finset.range (n + 1)).filter (fun r => ¬ r < r₀), 3 * (n : ℝ) ^ (2 * r) * B r := by
        rw [Finset.sum_filter_add_sum_filter_not]
    _ ≤ ∑ r ∈ Finset.range r₀, 3 * (n : ℝ) ^ (2 * r) * (Gs * (ρc ^ (2 * r) * ρ ^ (N - 2 * r)))
        + ∑ r ∈ Finset.Icc r₀ n, 3 * (n : ℝ) ^ (2 * r) * (G0 * Rr ^ N * Δ ^ r * Γ) := by
        apply add_le_add
        · calc ∑ r ∈ (Finset.range (n + 1)).filter (fun r => r < r₀), 3 * (n : ℝ) ^ (2 * r) * B r
              = ∑ r ∈ (Finset.range (n + 1)).filter (fun r => r < r₀),
                  3 * (n : ℝ) ^ (2 * r) * (Gs * (ρc ^ (2 * r) * ρ ^ (N - 2 * r))) := by
                refine Finset.sum_congr rfl (fun r hr => ?_)
                rw [hB]; dsimp only; rw [if_pos (Finset.mem_filter.mp hr).2]
            _ ≤ ∑ r ∈ Finset.range r₀, 3 * (n : ℝ) ^ (2 * r) * (Gs * (ρc ^ (2 * r) * ρ ^ (N - 2 * r))) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro r hr
                  exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
                · intro r _ _
                  have := pow_nonneg hρc0 (2 * r); have := pow_nonneg hρ (N - 2 * r)
                  positivity
        · calc ∑ r ∈ (Finset.range (n + 1)).filter (fun r => ¬ r < r₀), 3 * (n : ℝ) ^ (2 * r) * B r
              = ∑ r ∈ (Finset.range (n + 1)).filter (fun r => ¬ r < r₀),
                  3 * (n : ℝ) ^ (2 * r) * (G0 * Rr ^ N * Δ ^ r * Γ) := by
                refine Finset.sum_congr rfl (fun r hr => ?_)
                rw [hB]; dsimp only; rw [if_neg (Finset.mem_filter.mp hr).2]
            _ = ∑ r ∈ Finset.Icc r₀ n, 3 * (n : ℝ) ^ (2 * r) * (G0 * Rr ^ N * Δ ^ r * Γ) := by
                apply Finset.sum_congr
                · ext r
                  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, not_lt]
                  omega
                · intro r _; rfl
            _ ≤ _ := le_rfl

end H1Lichtman

#print axioms H1Lichtman.cota_colisao
