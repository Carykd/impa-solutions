import Checker
import Levels

set_option autoImplicit false
set_option linter.deprecated false

theorem applyMerged_checked_props {lv : LevelData} {m : MergedData}
    {u : Nat → Nat} {p a : Nat}
    (h : (applyMerged lv m u p a).2.2.1 = true) :
    u a ≠ 0 ∧
    (applyMerged lv m u p a).1 = stepMerged lv m u p a ∧
    (applyMerged lv m u p a).2.1 = p ^^^ 1 := by
  unfold applyMerged at h ⊢
  by_cases hz : u a = 0
  · rw [if_pos hz] at h
    simp at h
  · rw [if_neg hz]
    simp [hz]

theorem applyMerged_unchecked_props {lv : LevelData} {m : MergedData}
    {u : Nat → Nat} {p a : Nat}
    (h : (applyMerged lv m u p a).2.2.1 = false) :
    (applyMerged lv m u p a).1 = u ∧ (applyMerged lv m u p a).2.1 = p := by
  unfold applyMerged at h ⊢
  by_cases hz : u a = 0
  · rw [if_pos hz] at h ⊢
    simp [hz]
  · rw [if_neg hz] at h
    simp [hz] at h

def VerifyRun (lv : LevelData) : (Nat → Nat) → Nat → List Nat → (Nat → Nat) × Nat
  | s, p, [] => (s, p)
  | s, p, i :: is =>
      let r := apply lv s p i
      VerifyRun lv r.1 r.2.1 is

theorem verify_to_merged {lv : LevelData} {m : MergedData}
    (hv : MergedValid lv m) :
    ∀ (seq : List Nat) (s u : Nat → Nat) (p : Nat),
      (∀ i, i ∈ seq → i < lv.N) →
      StateRep lv m s u → (p = 0 ∨ p = 1) →
      ∃ (actions : List Nat) (u' : Nat → Nat),
        (∀ a, a ∈ actions → a < m.M) ∧
        MergedSteps lv m u p actions u' (VerifyRun lv s p seq).2 ∧
        StateRep lv m (VerifyRun lv s p seq).1 u' := by
  intro seq
  induction seq with
  | nil =>
      intro s u p hseq hs hp
      refine ⟨[], u, ?_, ?_, hs⟩
      · intro a ha; simp at ha
      · exact ⟨rfl, rfl⟩
  | cons i rest ih =>
      intro s u p hseq hs hp
      have hiN : i < lv.N := hseq i (by simp)
      have hrestSeq : ∀ j, j ∈ rest → j < lv.N := fun j hj => hseq j (by simp [hj])
      let A := apply lv s p i
      let B := applyMerged lv m u p (m.repAt i)
      have hsim := apply_sim hv hs hiN hp
      dsimp only at hsim
      have hchk : A.2.2.1 = B.2.2.1 := hsim.1
      have hpar : A.2.1 = B.2.1 := hsim.2.1
      have hrep : StateRep lv m A.1 B.1 := hsim.2.2.1
      have hV : VerifyRun lv s p (i :: rest) = VerifyRun lv A.1 A.2.1 rest := rfl
      rw [hV]
      by_cases hBchk : B.2.2.1 = true
      · have hAchk : A.2.2.1 = true := by rw [hchk, hBchk]
        have hBprops := applyMerged_checked_props hBchk
        rcases hBprops with ⟨hne, hBstate, hBpar⟩
        have hApar : A.2.1 = p ^^^ 1 := hpar.trans hBpar
        have hp1 : (p ^^^ 1) = 0 ∨ (p ^^^ 1) = 1 := by
          rcases hp with rfl | rfl <;> simp
        have hrep' : StateRep lv m A.1 (stepMerged lv m u p (m.repAt i)) := by
          rw [← hBstate]
          exact hrep
        rcases ih A.1 (stepMerged lv m u p (m.repAt i)) (p ^^^ 1)
            hrestSeq hrep' hp1 with ⟨actionsTail, u', hwTail, htail, hrepFinal⟩
        refine ⟨m.repAt i :: actionsTail, u', ?_, ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | hmem
          · exact hv.repBound i hiN
          · exact hwTail a hmem
        · rw [mergedSteps_cons_iff]
          refine ⟨hne, ?_⟩
          have hparA : A.2.1 = p ^^^ 1 := hApar
          rw [hparA]
          exact htail
        · simpa [hApar] using hrepFinal
      · have hBfalse : B.2.2.1 = false := bool_false_of_not_true hBchk
        have hAfalse : A.2.2.1 = false := by rw [hchk, hBfalse]
        have hBprops := applyMerged_unchecked_props hBfalse
        rcases hBprops with ⟨hBstate, hBpar⟩
        have hApar : A.2.1 = p := hpar.trans hBpar
        have hrep' : StateRep lv m A.1 u := by
          rw [← hBstate]
          exact hrep
        rcases ih A.1 u p hrestSeq hrep' hp with ⟨actions, u', hw, hsteps, hrepFinal⟩
        refine ⟨actions, u', hw, ?_, ?_⟩
        · simpa [hApar] using hsteps
        · simpa [hApar] using hrepFinal

def targetsEqualB (lv : LevelData) : Bool :=
  allRange lv.N (fun i => lv.target 0 i == lv.target 1 i)

theorem targetsEqualB_sound {lv : LevelData} (h : targetsEqualB lv = true) :
    ∀ i, i < lv.N → lv.target 0 i = lv.target 1 i := by
  intro i hi
  have hb := allRange_sound h i hi
  exact beq_iff_eq.mp hb

theorem apply_parity_bound (lv : LevelData) (s : Nat → Nat) (p i : Nat)
    (hp : p = 0 ∨ p = 1) :
    (apply lv s p i).2.1 = 0 ∨ (apply lv s p i).2.1 = 1 := by
  unfold apply
  by_cases ht : lv.type i = 132
  · rw [if_pos ht]
    cases hl : lv.linkOf i with
    | none => exact hp
    | some a =>
        dsimp only [hl]
        split
        · rcases hp with rfl | rfl <;> simp
        · exact hp
  · rw [if_neg ht]
    by_cases hz : s i = 0
    · rw [if_pos hz]
      exact hp
    · rw [if_neg hz]
      rcases hp with rfl | rfl <;> simp

theorem verifyRun_parity (lv : LevelData) (seq : List Nat) :
    ∀ (s : Nat → Nat) (p : Nat), (p = 0 ∨ p = 1) →
      (VerifyRun lv s p seq).2 = 0 ∨ (VerifyRun lv s p seq).2 = 1 := by
  induction seq with
  | nil =>
      intro s p hp
      exact hp
  | cons i rest ih =>
      intro s p hp
      dsimp only [VerifyRun]
      exact ih (apply lv s p i).1 (apply lv s p i).2.1 (apply_parity_bound lv s p i hp)

theorem verified_seq_impossible {lv : LevelData} {m : MergedData}
    {left right : Node} {words : Array Nat}
    (hv : MergedValid lv m) (hsmall : 2 * m.M < HIDDEN)
    (hteq : ∀ i, i < lv.N → lv.target 0 i = lv.target 1 i)
    (htop : ValidTop lv m left right)
    (hinv : RootInvariant m left right words)
    (seq : List Nat) (hseq : ∀ i, i ∈ seq → i < lv.N)
    (hgoal : isGoal lv
      (VerifyRun lv (fun i => lv.initAt i) 0 seq).1
      (VerifyRun lv (fun i => lv.initAt i) 0 seq).2 = true) : False := by
  let initS : Nat → Nat := fun i => lv.initAt i
  let r := VerifyRun lv initS 0 seq
  have hgoalR : isGoal lv r.1 r.2 = true := by
    dsimp only [r, initS]
    exact hgoal
  rcases verify_to_merged hv seq initS (MergedInit lv m) 0 hseq
      (init_stateRep hv) (Or.inl rfl) with ⟨actions, u', hw, hsteps, hrep⟩
  have hrepR : StateRep lv m r.1 u' := by
    dsimp only [r, initS]
    exact hrep
  have hgoalI := (isGoal_eq_true_iff lv r.1 r.2).mp hgoalR
  have hpFinal := verifyRun_parity lv seq initS 0 (Or.inl rfl)
  have hgoalMerged : ∀ c, c < m.M →
      u' c = lv.target 0 (m.canonAt c) := by
    intro k hk
    have hc := hv.canonBound k hk
    have hr := hrepR (m.canonAt k) hc.1
    rw [hc.2] at hr
    have hg := hgoalI (m.canonAt k) hc.1
    have htar : lv.target r.2 (m.canonAt k) = lv.target 0 (m.canonAt k) := by
      rcases hpFinal with h0 | h1
      · rw [h0]
      · rw [h1]
        exact (hteq (m.canonAt k) hc.1).symm
    rw [← hr, hg, htar]
  exact validTop_blocks_run hv hsmall htop hinv actions u' r.2 hw hsteps hgoalMerged

/-! ## Concrete Lv72 / Lv73 certificates -/

def cert72Text : String := include_str "../lean_cert/lv72.cert"
def cert73Text : String := include_str "../lean_cert/lv73.cert"

theorem mergedValid72 : MergedValid level72Data merged72Data :=
  mergedOK_sound (by native_decide)

theorem mergedValid73 : MergedValid level73Data merged73Data :=
  mergedOK_sound (by native_decide)

theorem small72 : 2 * merged72Data.M < HIDDEN := by decide
theorem small73 : 2 * merged73Data.M < HIDDEN := by decide

theorem targetsEqual72 :
    ∀ i, i < level72Data.N → level72Data.target 0 i = level72Data.target 1 i :=
  targetsEqualB_sound (by native_decide)

theorem targetsEqual73 :
    ∀ i, i < level73Data.N → level73Data.target 0 i = level73Data.target 1 i :=
  targetsEqualB_sound (by native_decide)

theorem check72 : checkString level72Data merged72Data cert72Text = true := by
  native_decide

theorem check73 : checkString level73Data merged73Data cert73Text = true := by
  native_decide

theorem level72_no_verified_seq (seq : List Nat)
    (hseq : ∀ i, i ∈ seq → i < level72Data.N)
    (hgoal : isGoal level72Data
      (VerifyRun level72Data (fun i => level72Data.initAt i) 0 seq).1
      (VerifyRun level72Data (fun i => level72Data.initAt i) 0 seq).2 = true) :
    False := by
  rcases checkString_valid check72 with ⟨left, right, words, htop, hinv⟩
  exact verified_seq_impossible mergedValid72 small72 targetsEqual72 htop hinv seq hseq hgoal

theorem level73_no_verified_seq (seq : List Nat)
    (hseq : ∀ i, i ∈ seq → i < level73Data.N)
    (hgoal : isGoal level73Data
      (VerifyRun level73Data (fun i => level73Data.initAt i) 0 seq).1
      (VerifyRun level73Data (fun i => level73Data.initAt i) 0 seq).2 = true) :
    False := by
  rcases checkString_valid check73 with ⟨left, right, words, htop, hinv⟩
  exact verified_seq_impossible mergedValid73 small73 targetsEqual73 htop hinv seq hseq hgoal
