module

public import Brunnian.Links.PuncturedTube
public import Brunnian.Geometry.Reassembly

/-! # Applying a local operation in every tube of a disjoint system -/

@[expose] public section
noncomputable section
namespace Brunnian.Ends

open Set Function KnotUnits
variable {ι : Type} {u : ι → V → V} {X A B : Region} {x : V} {i : ι} {f g : V → V}

open Classical in
def act (u : ι → V → V) (f : V → V) (x : V) : V :=
  if h : ∃ i, ∃ z ∈ cap, u i z = x then u h.choose (f h.choose_spec.choose) else x

theorem act_out (h : x ∉ solids cap u) : act u f x = x := by
  have e : ¬ ∃ i, ∃ z ∈ cap, u i z = x := fun e => h (mem_iUnion.mpr e)
  simp [act,e]

theorem act_at (t : Tubes cap X u) (f : V → V) (i : ι) {z : V} (hz : z ∈ cap) :
    act u f (u i z) = u i (f z) := by
  have a : ∃ j, ∃ y ∈ cap, u j y = u i z := ⟨i,z,hz,rfl⟩
  have uniq : ∀ j y, y ∈ cap → u j y = u i z → u j (f y) = u i (f z) := by
    intro j y hy e
    by_cases h : j = i
    · subst j
      rw [(t.emb i).inj hy hz e]
    exact (disjoint_left.mp (t.disjoint h) ⟨y,hy,e⟩ ⟨z,hz,rfl⟩).elim
  simp only [act,dite_eq_left a]
  exact uniq _ _ a.choose_spec.choose_spec.1 a.choose_spec.choose_spec.2

theorem act_at' (t : Tubes cap X u) {f : V → V} {k : V → V} (i : ι)
    (h : LeftInvOn k (u i) cap) : EqOn (act u f) (u i ∘ f ∘ k) (u i '' cap) := by
  rintro _ ⟨z,hz,rfl⟩
  rw [act_at t f i hz,comp_apply,comp_apply,h hz]

theorem core_test (t : Tubes cap X u) (h : A ⊆ cap) (i : ι) {z : V} (hz : z ∈ cap) :
    u i z ∈ solids A u ↔ z ∈ A := by
  refine ⟨fun a => ?_,fun a => mem_iUnion.mpr ⟨i,z,a,rfl⟩⟩
  obtain ⟨j,y,hy,e⟩ := mem_iUnion.mp a
  by_cases k : j = i
  · subst j
    exact (t.emb i).inj (h hy) hz e ▸ hy
  exact (disjoint_left.mp (t.disjoint k) ⟨y,h hy,e⟩ ⟨z,hz,rfl⟩).elim

theorem act_maps {M : Region} (t : Tubes cap X u) (hm : solids cap u ⊆ M)
    (sub : B ⊆ cap) (h : MapsTo f (cap \ A) (cap \ B)) :
    MapsTo (act u f) (M \ solids A u) (M \ solids B u) := by
  intro x hx
  by_cases k : x ∈ solids cap u
  · obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp k
    have a := h (show z ∈ cap \ A from
      ⟨hz,fun e => hx.2 (mem_iUnion.mpr ⟨j,z,e,rfl⟩)⟩)
    rw [act_at t _ j hz]
    exact ⟨hm (mem_iUnion.mpr ⟨j,_,a.1,rfl⟩),fun e => a.2 ((core_test t sub j a.1).mp e)⟩
  · rw [act_out k]
    exact ⟨hx.1,fun e => k (iUnion_mono (fun _ => image_mono sub) e)⟩

theorem act_left {M : Region} (t : Tubes cap X u)
    (h : MapsTo f (cap \ A) cap) (e : LeftInvOn g f (cap \ A)) :
    LeftInvOn (act u g) (act u f) (M \ solids A u) := by
  intro x hx
  by_cases k : x ∈ solids cap u
  · obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp k
    have a : z ∈ cap \ A := ⟨hz,fun y => hx.2 (mem_iUnion.mpr ⟨j,z,y,rfl⟩)⟩
    rw [act_at t _ j hz,act_at t _ j (h a),e a]
  · rw [act_out k,act_out k]

theorem act_fixed (t : Tubes cap X u) (h : EqOn f id seam) :
    EqOn (act u f) id (drill cap X u) := by
  intro z hz
  by_cases k : z ∈ solids cap u
  · obtain ⟨j,x,hx,rfl⟩ := mem_iUnion.mp k
    have a : x ∈ bd4 cap := ⟨hx,fun v => (mem_drill.mp hz).2 j ⟨x,v,rfl⟩⟩
    rw [act_at t _ j hx,h (standard_shapes.capFace.le a)]
    rfl
  exact act_out k

theorem inverse_on {k : V → V} {M : Region} (h : LeftInvOn k (u i) cap) :
    MapsTo k ((M \ solids A u) ∩ u i '' cap) (cap \ A) := by
  rintro _ ⟨hy,z,hz,rfl⟩
  rw [h hz]
  exact ⟨hz,fun e => hy.2 (mem_iUnion.mpr ⟨i,z,e,rfl⟩)⟩

end Brunnian.Ends
