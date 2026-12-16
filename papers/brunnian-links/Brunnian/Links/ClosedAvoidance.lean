module

public import Brunnian.Background.Circles
public import Brunnian.Links.Avoidance

/-!
# Pushing closed tubes away from spanning disks

For the divisibility argument the isotopy fixes the whole unlink at
all times. The spanning disks can miss even the closed tubes.
-/

@[expose] public section
noncomputable section
namespace Brunnian.ClosedAvoidance
open Set Function KnotUnits

variable {M X S C : Region} {F : ℝ × V → ℝ × V}

theorem extend_track (hx : X = M \ S) (hs : IsClosed S) (hc : IsCompact C) (cs : C ⊆ X)
    (h : TrackMap true X F) (fix : EqOn F id (TrackSpace (X \ C))) :
    ∃ A, TrackMap true M A ∧ EqOn A F (TrackSpace X) ∧ EqOn A id (TrackSpace S) := by
  classical
  let A := (TrackSpace X).piecewise F id
  have he : EqOn A F (TrackSpace X) := piecewise_eqOn _ _ _
  have out : EqOn A id (TrackSpace Cᶜ) := by
    intro z hz
    by_cases h' : z ∈ TrackSpace X
    · exact (he h').trans (fix ⟨h'.1,h'.2,hz.2⟩)
    exact piecewise_eqOn_compl _ _ _ h'
  have sm : SmoothOn A (TrackSpace M) := by
    apply SmoothOn.of_local
    intro z hz
    by_cases hin : z.2 ∈ C
    · have hsub : TrackSpace M ∩ Prod.snd ⁻¹' Sᶜ ⊆ TrackSpace X :=
        fun w hw => ⟨hw.1.1,hx.ge ⟨hw.1.2,hw.2⟩⟩
      exact ⟨_,hs.isOpen_compl.preimage continuous_snd,(hx.le (cs hin)).2,
        ((h.smooth rfl).congr he).mono hsub⟩
    · have hsub : TrackSpace M ∩ Prod.snd ⁻¹' Cᶜ ⊆ TrackSpace Cᶜ :=
        fun w hw => ⟨hw.1.1,hw.2⟩
      exact ⟨_,hc.isClosed.isOpen_compl.preimage continuous_snd,hin,
        ((SmoothOn.id _).congr out).mono hsub⟩
  refine ⟨A,⟨?_,?_,sm.continuousOn,fun _ => sm⟩,he,?_⟩
  · intro z hz
    by_cases hin : z.2 ∈ C
    · have hz' : z ∈ TrackSpace X := ⟨hz.1,cs hin⟩
      rw [he hz']
      exact ⟨(h.maps hz').1,(hx.le (h.maps hz').2).1⟩
    · rw [out ⟨hz.1,hin⟩]
      exact hz
  · intro z hz
    by_cases hin : z.2 ∈ C
    · have hz' : z ∈ TrackSpace X := ⟨hz.1,cs hin⟩
      rw [he hz',h.level _ hz']
    · rw [out ⟨hz.1,hin⟩]
      rfl
  · exact fun z hz => out ⟨hz.1,fun h' => (hx.le (cs h')).2 hz.2⟩

theorem ambient_extension (hx : X = M \ S) (hs : IsClosed S) (hc : IsCompact C) (cs : C ⊆ X)
    (H : Motion true X (X \ C)) :
    ∃ J : Motion true M S, EqOn J.last H.last X := by
  let g := H.symm sdiff_subset
  obtain ⟨A,hA,ax,as'⟩ := extend_track hx hs hc cs H.forward (fun _ hz => H.fixed _ hz.1 _ hz.2)
  obtain ⟨B,hB,bx,bs⟩ := extend_track hx hs hc cs H.backward (fun _ hz => g.fixed _ hz.1 _ hz.2)
  have hl : LeftInvOn B A (TrackSpace M) := by
    intro z hz
    by_cases hz' : z.2 ∈ S
    · rw [as' ⟨hz.1,hz'⟩,id_eq,bs ⟨hz.1,hz'⟩,id_eq]
    · have a : z ∈ TrackSpace X := ⟨hz.1,hx.ge ⟨hz.2,hz'⟩⟩
      rw [ax a,bx (H.forward.maps a),H.left a]
  have hr : LeftInvOn A B (TrackSpace M) := by
    intro z hz
    by_cases hz' : z.2 ∈ S
    · rw [bs ⟨hz.1,hz'⟩,id_eq,as' ⟨hz.1,hz'⟩,id_eq]
    · have a : z ∈ TrackSpace X := ⟨hz.1,hx.ge ⟨hz.2,hz'⟩⟩
      rw [bx a,ax (H.backward.maps a),H.right a]
  have hzero : ∀ x ∈ M, A (0,x) = (0,x) := by
    intro x hm
    by_cases h : x ∈ S
    · exact as' ⟨left_mem_Icc.mpr zero_le_one,h⟩
    exact (ax ⟨left_mem_Icc.mpr zero_le_one,hx.ge ⟨hm,h⟩⟩).trans (H.start x (hx.ge ⟨hm,h⟩))
  exact ⟨⟨A,B,hA,hB,hl,hr,hzero,fun _ ht _ h => as' ⟨ht,h⟩⟩,
    fun x h => congrArg Prod.snd (ax ⟨right_mem_Icc.mpr zero_le_one,h⟩)⟩

variable {ι κ : Type} [Finite ι] [Finite κ] {u : κ → V → V} {b : ι → V → V}

theorem closed_tubes_away (D : LinkData ι) (P : AvoidanceInputs)
    (p : Curve.RelativeTransversality) (e : Curve.IsotopyExtension)
    (t : TubularUniqueness handle (sphere 1))
    (hb : ∀ i, IsEmb (b i) (disk 3) (sphere 4)) (bL : ∀ i, b i '' sphere 2 = D.L i)
    (hu : Tubes handle D.O.pts u) (hr : ∀ i, Represents D.O (u i) 1) :
    ∃ H : Motion true (sphere 4) (⋃ i, D.L i),
      ∀ i j, Disjoint (H.last '' (u j '' handle)) (b i '' disk 3) := by
  obtain ⟨S,hS,c,_⟩ := P.link.round
  obtain ⟨W,op,hit,free⟩ := P.thin S c b (by rw [hS]; exact hb)
  rw [hS] at hit
  have fa (i : ι) : Disjoint W (D.L i) := by
    rw [← bL]
    exact (free i).mono_right (image_mono (sphere_disk_subset 2))
  obtain ⟨v,hv,vr,sub⟩ := D.small_tubes (κ := κ) P op hit fa
  obtain ⟨C,hc,cs,H,h⟩ := move_representatives p e t hu hv hr vr
  obtain ⟨J,he⟩ := ambient_extension D.open_eq (D.support_closed P.shapes) hc
    (cs.trans inside_subset) H
  refine ⟨J,fun i j => ?_⟩
  rw [image_congr (he.mono (hu.maps j).image_subset),(h j).1]
  exact (free i).mono_left (sub j)

theorem spanning_away_from_closed_tubes (D : LinkData ι) (P : AvoidanceInputs)
    (p : Curve.RelativeTransversality) (e : Curve.IsotopyExtension)
    (t : TubularUniqueness handle (sphere 1))
    (un : Spanned D.L (sphere 4))
    (hu : Tubes handle D.O.pts u) (hr : ∀ i, Represents D.O (u i) 1) :
    Spanned D.L (sphere 4 \ ⋃ j, u j '' handle) := by
  obtain ⟨b,hb,bd,bL⟩ := un
  obtain ⟨H,h⟩ := closed_tubes_away D P p e t hb bL hu hr
  let J := H.symm D.union_sub
  have hd := J.diff D.union_sub
  have hf : LeftInvOn H.last J.last (sphere 4) := J.left_last D.union_sub
  refine ⟨fun i => J.last ∘ b i,fun i => (hd.toIsEmb.comp (hb i)).restrict Subset.rfl ?_,?_,?_⟩
  · intro x hx
    refine ⟨hd.maps ((hb i).maps hx),?_⟩
    intro hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    exact disjoint_left.mp (h i j) ⟨_,hj,hf ((hb i).maps hx)⟩ ⟨x,hx,rfl⟩
  · intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact disjoint_left.mp (bd hij) ⟨x,hx,rfl⟩ ⟨y,hy,hd.inj ((hb j).maps hy) ((hb i).maps hx) he⟩
  · intro i
    rw [image_comp,bL,image_congr (J.last_fixed.mono (subset_iUnion D.L i)),image_id]

end Brunnian.ClosedAvoidance
