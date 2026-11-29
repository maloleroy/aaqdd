module
public import Aaqdd.Gram

/-! End-to-end enclosure and width theorems for the executable kernel. -/
@[expose] public section
namespace Aaqdd

private noncomputable def rest (p : Chain n) (i : Fin n) (x : Bits n) : ℂ :=
  ∏ j ∈ Finset.univ.erase i, (p[j].atBit (x j)).val

private theorem split_site (p : Chain n) (i : Fin n) (x : Bits n) :
    p.ket x = rest p i x * (p[i].atBit (x i)).val :=
  (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm

private theorem split_set (p : Chain n) (i : Fin n) (x : Bits n) (spin : Spin) :
    Chain.ket (p.set i spin) x = rest p i x * (spin.atBit (x i)).val := by
  rw [split_site _ i]
  change _ * ((p.set i spin)[i.val].atBit _).val = _
  rw [Vector.getElem_set_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have h := Finset.ne_of_mem_erase hj
  change (((p.set i spin)[j.val]).atBit _).val = _
  simp [Ne.symm (Fin.val_ne_of_ne h)]

private theorem split_update (p : Chain n) (i : Fin n) (x : Bits n) (b : Bool) :
    p.ket (Function.update x i b) = rest p i x * (p[i].atBit b).val := by
  rw [split_site _ i, Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem Chain.act_spec (p : Chain n) (i : Fin n) (op : Local) (x : Bits n) :
    (p.act op i).ket x = op.onKet i p.ket x := by
  rw [act, split_set, Local.apply_spec]
  simp [Local.onKet, split_update, Spin.atBit, Local.mix_scale]

theorem Chain.project_spec (p : Chain n) (i : Fin n) (b : Bool) (x : Bits n) :
    (p.project i b).ket x = if x i = b then p.ket x else 0 := by
  rw [project, split_set, split_site p i]
  cases b <;> cases hx : x i <;> simp [Spin.atBit]

private theorem act_project (p : Chain n) (op : Local) (c t : Fin n) (ne : c ≠ t)
    (x : Bits n) : ((p.project c true).act op t).ket x =
      if x c then op.onKet t p.ket x else 0 := by
  simp [Chain.act_spec, Local.onKet, Chain.project_spec, Function.update_of_ne ne]
  cases h : x c <;> cases op <;> cases x t <;> simp [Local.mix]

private theorem zero_site (p : Chain n) (i : Fin n) (b : Bool)
    (h : p[i].atBit b = Amp.zero) (x : Bits n) (hx : x i = b) : p.ket x = 0 := by
  rw [split_site _ i, hx, h, Amp.val_zero, mul_zero]

theorem Gate.expand_spec (g : Gate n) (p : Chain n) :
    ketSum (g.expand p) = g.onKet p.ket := by
  apply PiLp.ext; intro x
  cases g with
  | single op i => simp [expand, onKet, Chain.act_spec]
  | ctrl op c t ne =>
    simp only [expand, onKet, PiLp.toLp_apply]
    split
    · rename_i h
      cases hx : x c <;> simp
      have z := zero_site p c true h
      rw [z x hx]
      simp [Local.onKet, z _ (by simpa [Function.update_of_ne ne] using hx :
        Function.update x t false c = true), z _ (by simpa [Function.update_of_ne ne] using hx :
        Function.update x t true c = true)]
      cases op <;> cases x t <;> simp [Local.mix]
    · split
      · rename_i h
        cases hx : x c <;> simp [Chain.act_spec]
        have z := zero_site p c false h
        rw [z x hx]
        simp [Local.onKet, z _ (by simpa [Function.update_of_ne ne] using hx :
          Function.update x t false c = false), z _ (by simpa [Function.update_of_ne ne] using hx :
          Function.update x t true c = false)]
        cases op <;> cases x t <;> simp [Local.mix]
      · simp [act_project _ _ _ _ ne, Chain.project_spec]
        cases x c <;> simp

theorem Gate.onKet_zero (g : Gate n) : g.onKet 0 = 0 :=
  norm_eq_zero.mp (by rw [g.isometry, norm_zero])

theorem Gate.onKet_add (g : Gate n) (u v : Ket n) : g.onKet (u+v) = g.onKet u + g.onKet v := by
  have h := g.onKet_sub (u+v) v
  rw [add_sub_cancel_right] at h
  exact (eq_add_of_sub_eq h.symm)

private theorem expand_all (g : Gate n) (ps : List (Chain n)) :
    ketSum (ps.flatMap g.expand) = g.onKet (ketSum ps) := by
  induction ps with
  | nil => simp [g.onKet_zero]
  | cons p ps ih =>
    simp only [List.flatMap_cons, ketSum_cons, Gate.onKet_add, ← ih, ← g.expand_spec]
    simp [ketSum]

private theorem triangle_bound (ps : List (Chain n)) :
    ‖ketSum ps‖ ≤ (((ps.map Chain.cost).sum : ℚ) : ℝ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [ketSum_cons, List.map_cons, List.sum_cons, Rat.cast_add]
    exact (norm_add_le _ _).trans (add_le_add p.norm_le_cost ih)

private theorem lost_bound (ps : List (Chain n)) : ‖ketSum ps‖ ≤ (discardCost ps : ℝ) := by
  have ht := triangle_bound ps
  have hg := sqrtUpper_spec _ (norm_nonneg (ketSum ps)) _
    ((gramMass_spec ps) ▸ (gramMass ps).le_upper)
  match ps with
  | [] => simp [discardCost]
  | [p] => simpa [discardCost] using ht
  | _ :: _ :: _ => simpa [discardCost] using le_min ht hg

theorem prioritize_perm (budget : Nat) (ps : List (Chain n)) : (prioritize budget ps).Perm ps := by
  unfold prioritize
  split
  · rfl
  · simpa [List.map_map, Function.comp_def] using
      (List.mergeSort_perm (ps.map fun p => (p.mass.upper, p))
        (fun a b => decide (a.1 ≥ b.1))).map Prod.snd

theorem State.step_sound (s : State n) (v : Ket n) (g : Gate n) (budget : Nat)
    (h : ‖v - ketSum s.terms‖ ≤ (s.radius : ℝ)) :
    ‖g.onKet v - ketSum (s.step budget g).terms‖ ≤ ((s.step budget g).radius : ℝ) := by
  let all := prioritize budget (s.terms.flatMap g.expand)
  have hs : ketSum (all.take budget) + ketSum (all.drop budget) = g.onKet (ketSum s.terms) := by
    rw [← expand_all]
    have perm := (prioritize_perm budget (s.terms.flatMap g.expand)).map Chain.ket
    rw [← show ketSum all = ketSum (s.terms.flatMap g.expand) from perm.sum_eq]
    simp [ketSum, ← List.sum_append]
  have he : g.onKet v - ketSum (all.take budget) =
      g.onKet (v - ketSum s.terms) + ketSum (all.drop budget) := by
    rw [g.onKet_sub, ← hs]; abel
  simp only [step, List.splitAt_eq, Rat.cast_add]
  rw [show ketSum ((prioritize budget (s.terms.flatMap g.expand)).take budget) = ketSum (all.take budget) from rfl, he]
  exact (norm_add_le _ _).trans (add_le_add ((g.isometry _).le.trans h) (lost_bound _))

abbrev zeroBits (x : Bits n) : Prop := ∀ i, x i = false

noncomputable def ground (n : Nat) : Ket n :=
  WithLp.toLp 2 fun x => if zeroBits x then 1 else 0

theorem initial_spec (n : Nat) : ketSum (State.initial n).terms = ground n := by
  classical
  apply PiLp.ext; intro x
  simp [State.initial, Chain.ket, ground, zeroBits, Spin.ground, Spin.atBit]
  by_cases h : ∀ i, x i = false
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Classical.not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases e : x i <;> simp_all

noncomputable def ideal (n : Nat) (gs : List (Gate n)) : Ket n :=
  gs.foldl (fun v g => g.onKet v) (ground n)

private theorem fold_sound (gs : List (Gate n)) (budget : Nat) (s : State n) (v : Ket n)
    (h : ‖v - ketSum s.terms‖ ≤ (s.radius : ℝ)) :
    let out := gs.foldl (State.step budget) s
    ‖gs.foldl (fun w g => g.onKet w) v - ketSum out.terms‖ ≤ (out.radius : ℝ) := by
  induction gs generalizing s v with
  | nil => exact h
  | cons g gs ih => exact ih _ _ (s.step_sound _ _ _ h)

theorem run_sound (n budget : Nat) (gs : List (Gate n)) :
    ‖ideal n gs - ketSum (run n budget gs).terms‖ ≤ ((run n budget gs).radius : ℝ) := by
  apply fold_sound
  rw [initial_spec, sub_self, norm_zero]; simp [State.initial]

private theorem amp_sum (l : List Amp) :
    (l.foldr Amp.add .zero).val = (l.map Amp.val).sum := by induction l <;> simp_all

theorem State.amplitude_spec (s : State n) (x : Bits n) :
    (s.amplitude x).val = ketSum s.terms x := by
  simp only [amplitude, amp_sum, List.map_map]
  induction s.terms with
  | nil => rfl
  | cons p ps ih => simp_all [Chain.amplitude_spec, Function.comp_def]

/-- Every query is enclosed in a closed disk in the complex plane. -/
theorem query_sound (n budget : Nat) (gs : List (Gate n)) (x : Bits n) :
    ‖ideal n gs x - ((run n budget gs).amplitude x).val‖ ≤ ((run n budget gs).radius : ℝ) := by
  rw [State.amplitude_spec]
  exact (PiLp.norm_apply_le (ideal n gs - ketSum (run n budget gs).terms) x).trans
    (run_sound n budget gs)

/-- A gate stages at most twice the incoming term count before reduction. -/
theorem expansion_size (g : Gate n) (ps : List (Chain n)) :
    (ps.flatMap g.expand).length ≤ 2 * ps.length := by
  have per (p : Chain n) : (g.expand p).length ≤ 2 := by
    cases g with
    | single => exact Nat.le_succ 1
    | ctrl op c t ne =>
      by_cases hi : p[c.val].hi = Amp.zero <;> by_cases lo : p[c.val].lo = Amp.zero <;> simp [Gate.expand, hi, lo]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := per p
    omega

theorem step_width (s : State n) (budget : Nat) (g : Gate n) :
    (s.step budget g).terms.length ≤ budget := by simp [State.step, List.splitAt_eq]

theorem run_width (n budget : Nat) (hb : 0 < budget) (gs : List (Gate n)) :
    (run n budget gs).terms.length ≤ budget := by
  have aux (l : List (Gate n)) (s : State n) (h : s.terms.length ≤ budget) :
      (l.foldl (State.step budget) s).terms.length ≤ budget := by
    induction l generalizing s with
    | nil => exact h
    | cons g gs ih => exact ih _ (step_width ..)
  exact aux _ _ hb

end Aaqdd
