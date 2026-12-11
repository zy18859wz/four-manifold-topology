import SurfaceConcordance.GraphSixAnnuli
import SurfaceConcordance.BlockFold

/-! Rescale the original Möbius band to its central half, then paste the
extending annulus on the outer quarters, identified by the half-turn.
The resulting map is a closed topological embedding with the actual rim. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann Mobius reflect rim)
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

def middleI (t : I) : I :=
  ⟨1/4+(t:ℝ)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

def middle : C(I,I) := ⟨middleI,by unfold middleI; fun_prop⟩

theorem middle_flip (t : I) : middle (reflect.d t) = reflect.d (middle t) := by
  apply Subtype.ext
  change 1/4+(1-(t:ℝ))/2 = 1-(1/4+(t:ℝ)/2)
  ring

def shrink : C(Mobius,Mobius) := reflect.induce reflect middle middle_flip
theorem shrink_inj : Function.Injective shrink := by
  apply reflect.induce_injective
  intro x y h
  have eq : 1/4+(x:ℝ)/2 = 1/4+(y:ℝ)/2 := congrArg Subtype.val h
  exact Subtype.ext (by linarith)

def flank (t : I) : I :=
  ⟨(1-(t:ℝ))/4,by constructor <;> linarith [t.property.1,t.property.2]⟩
def outer : C(Ann,Mobius) :=
  ⟨fun a => reflect.q (flank a.1,a.2),
    reflect.continuous_q.comp ((Continuous.subtype_mk (by fun_prop) _).prodMk continuous_snd)⟩

theorem outer_inj : Function.Injective outer := by
  intro a b h
  rcases (reflect.eq (flank a.1,a.2) (flank b.1,b.2)).mp h with e|e
  · have eq : (1-(b.1:ℝ))/4 = (1-(a.1:ℝ))/4 :=
      congrArg (fun z : Ann => (z.1:ℝ)) e
    exact Prod.ext (Subtype.ext (by linarith)) (Prod.mk.inj e).2.symm
  · have eq : (1-(b.1:ℝ))/4 = 1-(1-(a.1:ℝ))/4 :=
      congrArg (fun z : Ann => (z.1:ℝ)) e
    linarith [a.1.property.1,b.1.property.1]

theorem join_outer (u : Cycle) : shrink (rim u) = outer (0,u) := by
  change reflect.q (middle 0,u) = reflect.q (flank 0,u)
  apply congrArg reflect.q
  refine Prod.ext (Subtype.ext ?_) rfl
  change (1/4:ℝ)+0/2 = (1-0)/4
  norm_num

theorem rim_outer (u : Cycle) : outer (1,u) = rim u := by
  change reflect.q (flank 1,u) = reflect.q (0,u)
  apply congrArg reflect.q
  refine Prod.ext (Subtype.ext ?_) rfl
  change ((1:ℝ)-1)/4 = 0
  norm_num

theorem intersection_outer {z : Mobius} {a : Ann} (h : shrink z = outer a) :
    a.1 = 0 ∧ z = rim a.2 := by
  obtain ⟨⟨t,u⟩,rfl⟩ := reflect.surj z
  have at0 : a.1 = 0 := by
    apply Subtype.ext
    change (a.1:ℝ) = 0
    rcases (reflect.eq (middle t,u) (flank a.1,a.2)).mp h with e|e
    · have eq : (1-(a.1:ℝ))/4 = 1/4+(t:ℝ)/2 := congrArg (fun z : Ann => (z.1:ℝ)) e
      linarith [t.property.1,a.1.property.1]
    · have eq : (1-(a.1:ℝ))/4 = 1-(1/4+(t:ℝ)/2) := congrArg (fun z : Ann => (z.1:ℝ)) e
      linarith [t.property.2,a.1.property.1]
  exact ⟨at0,shrink_inj (h.trans ((congrArg outer (show a = (0,a.2) from Prod.ext at0 rfl)).trans
    (join_outer a.2).symm))⟩

theorem mobius_union (z : Mobius) : z ∈ range shrink ∨ z ∈ range outer := by
  obtain ⟨⟨r,u⟩,rfl⟩ := reflect.surj z
  have outside (t : I) (v : Cycle) (h : (t:ℝ) ≤ 1/4) : reflect.q (t,v) ∈ range outer := by
    let a : I := ⟨1-4*(t:ℝ),by constructor <;> linarith [t.property.1]⟩
    have e : flank a = t := by
      apply Subtype.ext
      change (1-(1-4*(t:ℝ)))/4 = (t:ℝ)
      ring
    exact ⟨(a,v),congrArg reflect.q (Prod.ext e rfl)⟩
  by_cases h : (r:ℝ) ≤ 1/4
  · exact .inr (outside r u h)
  by_cases k : 3/4 ≤ (r:ℝ)
  · right
    rw [← reflect.q_turn (r,u)]
    exact outside _ _ (by change 1-(r:ℝ) ≤ 1/4; linarith)
  let b : I := ⟨2*(r:ℝ)-1/2,by constructor <;> linarith⟩
  have e : middle b = r := by
    apply Subtype.ext
    change 1/4+(2*(r:ℝ)-1/2)/2 = (r:ℝ)
    ring
  exact .inl ⟨reflect.q (b,u),congrArg reflect.q (Prod.ext e rfl)⟩

/-- A single extension from the actual embedded band and an arbitrary
embedded annulus in the first copy of Q with the specified initial rim. -/
theorem extend_band (n : ℤ) (a : C(Ann,Q)) (ha : IsClosedEmbedding a)
    (init : ∀ u, a (0,u) = topAnn (Concat.mid,u)) :
    ∃ b : C(Mobius,N), IsClosedEmbedding b ∧
      (∀ x, b (shrink x) = includedBand n x) ∧
      (∀ z, b (outer z) = includeQ (a z)) ∧
      (∀ u, b (rim u) = includeQ (a (1,u))) := by
  have common (u : Cycle) : includedBand n (rim u) = includeQ (a (0,u)) :=
    (identified_rim n u).trans (congrArg includeQ (init u).symm)
  obtain ⟨b,l,r⟩ := paste_ranges shrink outer shrink_inj outer_inj mobius_union
    (includedBand n) (includeQ.comp a) (by
      intro x z h
      obtain ⟨h₁,h₂⟩ := intersection_outer h
      rw [h₂,common]
      exact congrArg (includeQ.comp a) (Prod.ext h₁.symm rfl))
  have cross (x : Mobius) (z : Ann) (eq : b (shrink x) = b (outer z)) :
      shrink x = outer z := by
    rw [l,r] at eq
    obtain ⟨u,rfl⟩ := (band_in_Q_iff n _).mp ⟨a z,eq.symm⟩
    have e : (0,u) = z := ha.injective (embed_Q.injective ((common u).symm.trans eq))
    exact (join_outer u).trans (congrArg outer e)
  refine ⟨b,b.continuous.isClosedEmbedding ?_,l,r,fun u => (congrArg b (rim_outer u).symm).trans (r _)⟩
  intro x y e
  rcases mobius_union x with ⟨s,rfl⟩|⟨s,rfl⟩ <;> rcases mobius_union y with ⟨t,rfl⟩|⟨t,rfl⟩
  · rw [l,l] at e
    exact congrArg shrink ((embed_band n).injective e)
  · exact cross s t e
  · exact (cross t s e.symm).symm
  · rw [r,r] at e
    exact congrArg outer (ha.injective (embed_Q.injective e))

theorem attached_band (T : Set N) (n : ℤ) (a : C(Ann,Q)) (ha : IsClosedEmbedding a)
    (init : ∀ u, a (0,u) = topAnn (Concat.mid,u))
    (old : ∀ z, includedBand n z ∉ T) (meet : ∀ z, includeQ (a z) ∈ T ↔ z.1 = 1) :
    ∃ b : C(Mobius,N), IsClosedEmbedding b ∧
      (∀ x, b (shrink x) = includedBand n x) ∧
      (∀ z, b (outer z) = includeQ (a z)) ∧
      (∀ u, b (rim u) = includeQ (a (1,u))) ∧
      b ⁻¹' T = range rim := by
  obtain ⟨b,hb,l,r,rb⟩ := extend_band n a ha init
  refine ⟨b,hb,l,r,rb,?_⟩
  ext z
  rw [mem_preimage]
  constructor
  · intro h
    rcases mobius_union z with ⟨x,rfl⟩|⟨x,rfl⟩
    · rw [l] at h
      exact (old _ h).elim
    · rw [r] at h
      exact ⟨x.2,(rim_outer x.2).symm.trans (congrArg outer (Prod.ext ((meet x).mp h).symm rfl))⟩
  · rintro ⟨u,rfl⟩
    rw [rb]
    exact (meet _).mpr rfl

theorem sheet_bands {d : ℕ} (hd : 0 < d) (n : ℤ) :
    ∃ b : C(Mobius,N), IsClosedEmbedding b ∧
      (∀ x, b (shrink x) = includedBand n x) ∧
      (∀ z, b (outer z) = includeQ (straight hd z)) ∧
      (∀ u, b (rim u) = inclusion d (sheetCircle d u)) ∧
      b ⁻¹' sheets d = range rim := by
  obtain ⟨b,hb,l,r,rb,h⟩ := attached_band (sheets d) n (straight hd)
    (straight_emb hd) (straight_start hd)
    (fun z => over_V_free hd (v:=Klein.band n z) rfl) (straight_meets hd)
  exact ⟨b,hb,l,r,fun u => (rb u).trans (straight_end hd u),h⟩

theorem torus_bands (n : ℤ) :
    ∃ b : C(Mobius,N), IsClosedEmbedding b ∧
      (∀ x, b (shrink x) = includedBand n x) ∧
      (∀ z, b (outer z) = includeQ (elbow z)) ∧
      (∀ u, b (rim u) = torusMap (torusCircle u)) ∧
      b ⁻¹' range torusMap = range rim := by
  have old (z) : includedBand n z ∉ range torusMap := by
    rintro ⟨x,e⟩
    obtain ⟨t,h⟩ := torus_fold x
    obtain ⟨a,ha,_⟩ := (attach.cross (c₀ x.1,t) (Klein.band n z)).mp
      (h.symm.trans (congrArg fold e))
    exact seam_out a ⟨x.1,(congrArg (fun q : Q => q.1) ha).symm⟩
  obtain ⟨b,hb,l,r,rb,h⟩ := attached_band (range torusMap) n elbow elbow_emb
    elbow_start old elbow_meets
  exact ⟨b,hb,l,r,fun u => (rb u).trans (elbow_end u),h⟩

end SurfaceConcordance.GraphBuild.Cyclic


