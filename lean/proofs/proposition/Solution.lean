import Target
import KitamuraClosed

open MeasureTheory Filter
open scoped Topology

theorem wishpool_solution : wishpool_target_prop := by
  intro Ω mΩ μ hμ ε hIndep hUniform
  have strong := @E522.transferPM Ω ⟨μ⟩ hμ ε hIndep hUniform
    (fun _ => E522.complete_convergencePM _ (by positivity))
  have transform (ω : Ω) :
      Tendsto (fun n : ℕ => (2 * E522.rawCount (fun k => ε k ω) n : ℝ) / n)
        atTop (𝓝 1) ↔
      Tendsto (fun n : ℕ => (E522.rawCount (fun k => ε k ω) n : ℝ) / n)
        atTop (𝓝 (1 / 2 : ℝ)) := by
    constructor
    · intro h
      convert h.div_const 2 using 1
      funext n
      ring
    · intro h
      have h' := tendsto_const_nhds (x := (2 : ℝ)) |>.mul h
      convert h' using 1
      · funext n
        ring
      · norm_num
  have he :
      {ω | Tendsto (fun n : ℕ => (2 * E522.rawCount (fun k => ε k ω) n : ℝ) / n) atTop (𝓝 1)}
        = {ω | Tendsto (fun n : ℕ => (E522.rawCount (fun k => ε k ω) n : ℝ) / n) atTop
          (𝓝 (1 / 2 : ℝ))} := by
    ext ω
    exact transform ω
  rw [he] at strong
  simpa only [E522.rawCount, Multiset.countP_eq_card_filter] using strong
