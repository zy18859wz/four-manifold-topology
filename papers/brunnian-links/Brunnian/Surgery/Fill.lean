module

public import Brunnian.Surgery.Drill

/-!
# Van Kampen for attaching caps

The calculation is for parametrized embeddings of the common exterior,
so it need not literally be a subset of the target. Every attaching
generator can have an independent sign and an independent whisker.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits

/-- The only additional product facts needed for filling the circle tubes. -/
structure CapFacts : Prop where
  model : ∃ C : Four, C.pts = cap ∧ Subsingleton C.π
  compact : IsCompact cap
  face : bd4 cap = seam
  connected : IsConnected seam

variable {Y D A : Four} {v : V → V}

theorem CapFacts.cut (T : CapFacts) (P : ExcisionInputs) (h : IsEmb v cap (int4 Y.pts)) :
    ∃ B : Four, B.pts = Y.pts \ v '' int4 cap := by
  obtain ⟨C,hc,_⟩ := T.model
  let a := Emb.ofMap C Y (f := v) (by rw [hc]; exact Partner.emb_region h)
  have hp : C.Compact := by unfold Body.Compact; rw [hc]; exact T.compact
  have hm : MapsTo a.f C.pts (int4 Y.pts) := by rw [hc]; exact h.maps
  have bd : IsConnected (bd4 C.pts) := by rw [hc,T.face]; exact T.connected
  obtain ⟨B,hb,_⟩ := P.cut a hp hm bd
  rw [hc] at hb
  exact ⟨B,hb⟩

theorem attach_cap (T : CapFacts) (P : ExcisionInputs) (h : IsEmb v cap (int4 Y.pts))
    (ha : A.pts = Y.pts \ v '' int4 cap) {x : A.π} (hx : Meridian A v x) :
    ∃ j : Emb A Y, j.f = id ∧ Relations j.π (fun _ : Unit => x) := by
  obtain ⟨C,hc,hs⟩ := T.model
  obtain ⟨S,k,e,hd,hk,rfl⟩ := hx
  let a := Emb.ofMap C Y (f := v) (by rw [hc]; exact Partner.emb_region h)
  let i := Emb.incl S C (by rw [hd,hc]; exact seam_subset_cap)
  have hp : C.Compact := by unfold Body.Compact; rw [hc]; exact T.compact
  have hm : MapsTo a.f C.pts (int4 Y.pts) := by rw [hc]; exact h.maps
  have hd' : S.pts = bd4 C.pts := by rw [hc,T.face,hd]
  have ha' : A.pts = Y.pts \ a.f '' int4 C.pts := by rw [hc]; exact ha
  obtain ⟨l,j,hl,hj,vk⟩ := P.vanKampen a hp hm ha' i hd' rfl
  have eq : EqOn l.f k.f S.pts := by rw [hl,hd]; exact hk.symm
  obtain ⟨z,hz⟩ := (l.induced.congr eq).conjugate k.induced
  refine ⟨j,hj,?_⟩
  rw [hz]
  exact (vk.one_relation hs e).conjugate_one z

variable {ι : Type} {u w : ι → V → V}

/-- All previously filled caps lie on the other side of the last attachment. -/
theorem cap_relations (T : CapFacts) (P : ExcisionInputs) [Finite ι]
    (h : Tubes cap Y.pts w) (j : Emb D Y) (hj : IsDiff j.f D.pts (drill cap Y.pts w))
    (x : ι → D.π) (hx : ∀ i, Meridian D (u i) (x i))
    (he : ∀ i, EqOn (j.f ∘ u i) (w i) seam) : Relations j.π x := by
  generalize hn : Nat.card ι = n
  induction n using Nat.strong_induction_on generalizing ι Y with
  | ind n ih =>
    cases isEmpty_or_nonempty ι with
    | inl hempty =>
      rw [drill_empty] at hj
      exact .empty (j.bijective hj)
    | inr hne =>
      obtain ⟨t⟩ := hne
      obtain ⟨B,hb⟩ := T.cut P (h.emb t)
      obtain ⟨k,ed⟩ := h.after_cut T.compact t hb
      rw [ed] at hj
      let l := Emb.ofMap D B (f := j.f) (Partner.emb_target hj.toIsEmb drill_subset)
      have m : Meridian B (w t) (l.π (x t)) := ((hx t).map l).congr (he t)
      obtain ⟨b,eb,p⟩ := attach_cap T P (h.emb t) hb m
      have ih' := ih _ ((remove_one_card t).trans_eq hn) k l hj
        (fun i => x i.val) (fun i => hx i.val) (fun i => he i.val) rfl
      have eq : EqOn (b.comp l).f j.f D.pts := by
        change EqOn (b.f ∘ j.f) _ _
        rw [eb,id_comp]
        exact fun _ _ => rfl
      obtain ⟨z,hz⟩ := ((b.comp l).induced.congr eq).conjugate j.induced
      exact (Relations.finish (x := x) t ih' p).rebase (MulAut.conj z) hz

/-- The fundamental group calculation, including surjectivity of the
specific homomorphism induced by the surgery identification. -/
theorem circle_surgery_group (T : CapFacts) (P : ExcisionInputs) (std : HandleFacts)
    [Finite ι] {X : Four} {p : V → V} (h : CircleSurgery X.pts Y.pts u w p)
    (i : Emb D X) (hd : D.pts = drill handle X.pts u) (hi : i.f = id)
    (j : Emb D Y) (hj : j.f = p) (x : ι → D.π)
    (hx : ∀ t, Represents X (u t) (i.π (x t))) :
    Surjective j.π ∧ j.π.ker = Subgroup.normalClosure (range x) := by
  have bi := drill_handles_iso P std h.old i hd hi
  have hm (t : ι) : Meridian D (u t) (x t) := by
    have a := ((hx t).tubeWord std (Partner.emb_region (h.old.emb t))).meridian std
    have he : EqOn (i.f ∘ u t) (u t) seam := by rw [hi,id_comp]; exact fun _ _ => rfl
    have b := Meridian.reflect i bi he (h.old.seam_emb std hd t) a
    exact (show (i.equiv bi).symm (i.π (x t)) = x t from
      (i.equiv bi).symm_apply_apply _) ▸ b
  have r := cap_relations T P h.new j (by rw [hj,hd]; exact h.outside) x hm
    (fun t => by rw [hj]; exact fun z hz => h.seamEq t z hz)
  exact ⟨r.onto,r.kernel⟩

def SurgeryExistence : Prop :=
  ∀ {ι : Type} [Finite ι] (X : Four) {u : ι → V → V}, Tubes handle X.pts u →
    ∃ Y : Four, ∃ v p, CircleSurgery X.pts Y.pts u v p

theorem surgeryInputs (T : CapFacts) (P : ExcisionInputs) (std : HandleFacts)
    (existsSurgery : SurgeryExistence) : SurgeryInputs :=
  ⟨existsSurgery,by
    intro ι _ X u h
    exact drill_handles P std h,by
    intro ι _ X Y u w p h D i hd hi j hj x hx
    exact circle_surgery_group T P std h i hd hi j hj x hx⟩

end Brunnian
