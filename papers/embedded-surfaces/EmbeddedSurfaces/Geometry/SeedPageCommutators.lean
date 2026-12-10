import EmbeddedSurfaces.Geometry.SeedPageBoundaryWord
/-! The based south traversal reads a commutator for each complete pair of
disks, and one final generator in odd genus. -/
noncomputable section
open OAI.AlgebraicTopology.VanKampen
open scoped commutatorElement
namespace EmbeddedSurfaces.Geometry.Seed.PageCommutators
open ProductMarking PageOrder PageCircuit PolygonTransport PageBoundaryWord
variable {g : ℕ}

def comms (g n : ℕ) (hn : 2*n≤g) : GroupAt g :=
  match n with
  | 0 => 1
  | j+1 => comms g j (by omega) * ⁅generator (⟨2*j,by omega⟩ : Fin g),
                                (generator (⟨2*j+1,by omega⟩ : Fin g))⁻¹⁆

private theorem word_congr {a b : ℕ} (ha : a≤count g) (hb : b≤count g) (h : a=b) :
    countWord g a ha=countWord g b hb := by subst b; rfl

private theorem read_bank (n : ℕ) (hn : n<count g) (i : Fin g) (b : Bool)
    (h : visit g n=slot i b) :
    switch (visit g n) (visit_lt hn) = if b then (generator i)⁻¹ else generator i := by
  have H {a : ℕ} (e : a=slot i b) (ha : a<2*g) : switch a ha=if b then (generator i)⁻¹ else generator i := by
    subst a; exact switch_slot i b
  exact H h _

private theorem step_four (g j : ℕ) (hj : 2*j+1<g) :
    countWord g (4*j+4) (by unfold count; omega) =
      countWord g (4*j) (by unfold count; omega) *
        ⁅generator (⟨2*j,by omega⟩ : Fin g),(generator (⟨2*j+1,by omega⟩ : Fin g))⁻¹⁆ := by
  let A : Fin g:=⟨2*j,by omega⟩
  let B : Fin g:=⟨2*j+1,by omega⟩
  have n0 : visit g (4*j)=slot A false := by
    unfold visit slot; dsimp [A]; split_ifs <;> omega
  have n1 : visit g (4*j+1)=slot B true := by
    unfold visit slot; dsimp [B]; split_ifs <;> omega
  have n2 : visit g (4*j+2)=slot A true := by
    unfold visit slot; dsimp [A]; split_ifs <;> omega
  have n3 : visit g (4*j+3)=slot B false := by
    unfold visit slot; dsimp [B]; split_ifs <;> omega
  have s (n : ℕ) (hn : n+1≤count g) : countWord g (n+1) hn =
      countWord g n (by omega)*switch (visit g n) (visit_lt (by omega)) := rfl
  rw [s (4*j+3),s (4*j+2),s (4*j+1),s (4*j),read_bank _ _ A false n0,read_bank _ _ B true n1,
    read_bank _ _ A true n2,read_bank _ _ B false n3]
  all_goals first | (simp [commutatorElement_def,mul_assoc,A,B]; done) | (unfold count; omega)

private theorem full_pairs (g n : ℕ) (h : 2*n≤g) :
    countWord g (4*n) (by unfold count; omega)=comms g n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : 4*(n+1)=4*n+4 := by omega
    exact (word_congr _ _ e).trans ((step_four g n (by omega)).trans
      (congrArg (fun x => x * _) (ih (by omega))))

/-- The all-even traversal has exactly the polygonal commutator word. -/
theorem even_word (r : ℕ) (hr : 0<r) :
    toLoop (pathClass (loop (2*r) (by omega))) = comms (2*r) r le_rfl := by
  rw [actual_word]
  have e : count (2*r)=4*r := by unfold count; omega
  exact (word_congr _ _ e).trans (full_pairs _ _ _)

/-- With increasing free-arc parameter, the odd south traversal ends with
the switch across the first bank of the adjacent last disk. -/
theorem odd_word (r : ℕ) :
    toLoop (pathClass (loop (2*r+1) (by omega))) =
      comms (2*r+1) r (by omega) * generator (PageGaps.lastDisk r) := by
  rw [actual_word]
  have e : count (2*r+1)=4*r+1 := by unfold count; omega
  have h : visit (2*r+1) (4*r)=slot (PageGaps.lastDisk r) false := by
    rw [(PageGaps.last_slots r).1]; unfold visit; split <;> omega
  refine (word_congr le_rfl (by omega) e).trans ?_
  change countWord (2*r+1) (4*r) _ * switch (visit (2*r+1) (4*r)) _=_
  rw [full_pairs _ _ (by omega),read_bank _ (by unfold count; omega) _ _ h]; rfl

end EmbeddedSurfaces.Geometry.Seed.PageCommutators
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCommutators.even_word
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCommutators.odd_word
