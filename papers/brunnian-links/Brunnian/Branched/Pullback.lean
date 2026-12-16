module

public import Brunnian.Branched.Spans

/-!
# Pulling back the whole family of sphere tubes

Each nonbranch cap is simply connected and lies wholly in the compact
exterior of the branch sphere. We lift it on every sheet and check
disjointness both across labels and across sheets. The branch cap itself
is retained under the additional label none.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set CoverGroups

variable {ι : Type} {D : LinkData ι} {i : ι} {d : ℕ} {v q : V → V}

namespace Branched

theorem other_cap (D : LinkData ι) (k : {k // k ≠ i}) :
    IsEmb (D.u k.val) cap (sphere 4 \ D.u i '' int4 cap) := by
  refine (D.tubes.emb k.val).restrict Subset.rfl (fun z hz => ⟨D.tubes.maps k.val hz,?_⟩)
  exact fun h => disjoint_left.mp (D.tubes.disjoint k.property)
    ⟨z,hz,rfl⟩ (image_mono inside_subset h)

theorem exterior_sub (D : LinkData ι) (i : ι) :
    D.X.pts ⊆ sphere 4 \ D.u i '' int4 cap := by
  rw [D.Xpts]
  exact fun _ hx => ⟨hx.1,(mem_drill.mp hx).2 i⟩

/-- An initial labelling. The sheet order may be changed once the
whiskers of the meridians are specified. -/
structure FullSystem (D : LinkData ι) (i : ι) (d : ℕ) (q : V → V) where
  F : LinkData (Option (SheetLabel i d))
  branch : CyclicBranched (D.u i) (F.u none) q d
  sheets : ∀ k : {k // k ≠ i}, Lifts d q cap (sphere 4 \ F.u none '' int4 cap)
    (D.u k.val) (fun j => F.u (some (j,k)))

theorem pull_caps [NeZero d] (H : Inputs) (a : CyclicBranched (D.u i) v q d) :
    ∃ l : SheetLabel i d → V → V, ∀ k : {k // k ≠ i},
      Lifts d q cap (sphere 4 \ v '' int4 cap) (D.u k.val) (fun j => l (j,k)) := by
  obtain ⟨X,_,hx,_⟩ := cut_tube H.links a.lift
  obtain ⟨Y,_,hy,_⟩ := cut_tube H.links a.base
  obtain ⟨A,hA,hsc⟩ := H.capBody
  have p : SmoothCoverOn d q X.pts Y.pts := by rw [hx,hy]; exact a.exterior
  have lift (k : {k // k ≠ i}) : ∃ l, Lifts d q cap (sphere 4 \ v '' int4 cap) (D.u k.val) l := by
    rw [← hx,← hA]
    exact simple_family simpleLift p hsc (by rw [hA,hy]; exact other_cap D k)
  choose l hl using lift
  exact ⟨fun t => l t.2 t.1,hl⟩

theorem pull_tubes (P : LinkInputs) (a : CyclicBranched (D.u i) v q d)
    {l : SheetLabel i d → V → V} (hl : ∀ k : {k // k ≠ i},
      Lifts d q cap (sphere 4 \ v '' int4 cap) (D.u k.val) (fun j => l (j,k))) :
    Tubes cap (sphere 4) (fun t => Option.elim t v l) := by
  have off (t : SheetLabel i d) : Disjoint (l t '' cap) (v '' cap) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨z,hz,rfl⟩ h
    have hq := (a.full _ (((hl t.2).emb t.1).maps hz).1).mpr h
    exact disjoint_left.mp (D.tubes.disjoint t.2.property)
      ⟨z,hz,((hl t.2).project t.1 hz).symm⟩ hq
  constructor
  · rintro (_|t)
    · exact a.lift
    · rw [P.sphere_interior]
      exact ((hl t.2).emb t.1).restrict Subset.rfl
        (fun _ hz => (((hl t.2).emb t.1).maps hz).1)
  · rintro (_|⟨j,k⟩) (_|⟨s,t⟩) h
    · exact (h rfl).elim
    · exact (off _).symm
    · exact off _
    · by_cases he : k = t
      · subst t
        exact (hl k).disjoint (show j ≠ s from fun e => h (by rw [e]))
      refine disjoint_left.mpr ?_
      rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,hwz⟩
      have heq : D.u t.val w = D.u k.val z := ((hl t).project s hw).symm.trans
        ((congrArg q hwz).trans ((hl k).project j hz))
      exact disjoint_left.mp (D.tubes.disjoint (Subtype.val_injective.ne he))
        ⟨z,hz,rfl⟩ ⟨w,hw,heq⟩

theorem full_exists [Finite ι] [NeZero d] (H : Inputs) (a : CyclicBranched (D.u i) v q d) :
    ∃ W : FullSystem D i d q, W.F.u none = v := by
  obtain ⟨l,hl⟩ := pull_caps H a
  obtain ⟨F,hF⟩ := link_of_tubes H.links (pull_tubes H.links a hl)
  refine ⟨⟨F,?_,?_⟩,by rw [hF]; rfl⟩
  · rw [hF]
    exact a
  · rw [hF]
    exact hl

namespace FullSystem

variable (W : FullSystem D i d q)

theorem preimage_part (k : {k // k ≠ i}) {S : Region} (hs : S ⊆ cap)
    {x : V} (hx : x ∈ sphere 4) :
    q x ∈ D.u k.val '' S ↔ ∃ j, x ∈ W.F.u (some (j,k)) '' S := by
  by_cases h : x ∈ W.F.u none '' int4 cap
  · have hn := (W.branch.full x hx).mpr (image_mono inside_subset h)
    refine iff_of_false (fun he => disjoint_left.mp (D.tubes.disjoint k.property)
      (image_mono hs he) hn) ?_
    rintro ⟨j,hj⟩
    exact disjoint_left.mp (W.F.tubes.disjoint (show some (j,k) ≠ none by simp))
      (image_mono hs hj) (image_mono inside_subset h)
  · exact (W.sheets k).parts (D.tubes.emb _).inj hs ⟨hx,h⟩

theorem lifted : LiftedTubes D i d q (fun t => W.F.u (some t)) :=
  ⟨fun t _ hz => (W.sheets t.2).project t.1 hz,
    fun k _ hx => W.preimage_part k Subset.rfl hx⟩

theorem preimage (H : Basis.Shapes) (x : V) (hx : x ∈ sphere 4) :
    q x ∈ D.X.pts ↔ x ∈ W.F.X.pts := by
  rw [D.Xpts,W.F.Xpts,mem_drill,mem_drill]
  have hn : d ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) W.branch.order)
  constructor
  · intro h
    refine ⟨hx,?_⟩
    rintro (_|t) he
    · obtain ⟨z,hz,rfl⟩ := he
      have hm : MapsTo (normalPower d) cap cap := fun _ h => (power_cap hn).mpr h
      have hpow := (power_int H.capFace hn hm (inside_subset hz)).mpr hz
      exact h.2 i ⟨_,hpow,(W.branch.formula z (inside_subset hz)).symm⟩
    · exact h.2 t.2.val ((W.preimage_part t.2 inside_subset hx).mpr ⟨t.1,he⟩)
  · intro h
    refine ⟨W.branch.maps hx,fun j hj => ?_⟩
    by_cases he : j = i
    · subst j
      exact (W.branch.exterior.maps ⟨hx,h.2 none⟩).2 hj
    · obtain ⟨k,hk⟩ := (W.preimage_part ⟨j,he⟩ inside_subset hx).mp hj
      exact h.2 (some (k,⟨j,he⟩)) hk

theorem restricted (H : Basis.Shapes) : SmoothCoverOn d q W.F.X.pts D.X.pts :=
  W.branch.exterior.pullback (exterior_sub W.F none) (exterior_sub D i)
    (fun x hx => W.preimage H x hx.1)

end FullSystem
end Branched
end Brunnian
