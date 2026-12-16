module

public import Brunnian.CoveringLink.Degrees
public import Brunnian.Satellite.Subtubes
public import Brunnian.Satellite.Unmarked
public import Brunnian.Branched.Restrict
public import Brunnian.Partner.Openness

/-!
# Allowing an arbitrary chart of the branch component

There need not be any relation between the two given normal structures on
the branch set. In particular no lift of a change of coordinates through
the power map is presumed. Shrink the given downstairs chart, pull this new
chart back to the satellite pattern, and reapply the construction.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits CoverGroups

/-- The smooth unlinking degrees, defined on the underlying sphere system.
There is no assigned branch tube or exterior in this definition. -/
def smoothUnlinkDegrees {ι : Type} (L : ι → Region) (i : ι) : Set ℕ :=
  {d | ∃ (N : Four) (u v q : V → V), u '' belt = L i ∧ BranchedSource N u v q d ∧
    SpannedSet N.pts (coveringSubset L i N.pts q)}

variable {ι : Type} [Finite ι] {M N : Four} {K : Tubed M} {w : FreeGroup ι}
    {u v q : V → V} {d : ℕ}

theorem Satellite.adapt_branch {U D : LinkData ι} (S : Satellite K w U D)
    (T : TubularUniqueness cap belt) (P : LinkInputs) (G : LinkShapes)
    {i : ι} (e : u '' belt = D.L i) (a : BranchedSource N u v q d) :
    ∃ (U' D' : LinkData ι) (_ : Satellite K w U' D') (v' : V → V),
      D'.L = D.L ∧ v' '' belt = v '' belt ∧ BranchedSource N (D'.u i) v' q d := by
  obtain ⟨X,hX,_,_⟩ := P.round
  have m : ManifoldDim 4 (sphere 4) := hX ▸ X.manifold
  obtain ⟨O,ho,eq⟩ := (Partner.emb_region (D.tubes.emb i)).open_inside m
  have hs : u '' belt ⊆ O :=
    e.le.trans ((image_mono (Round.belt_inside G.capFace)).trans (eq.le.trans inter_subset_right))
  obtain ⟨r,hr,hr',dis⟩ := Radial.radius G a.base ho.isClosed_compl
    (disjoint_compl_right.mono_left hs)
  have s : (u ∘ Radial.shrink r) '' cap ⊆ D.u i '' cap := by
    rintro x hx
    have h₀ : x ∈ sphere 4 :=
      inside_subset ((a.base.comp (Radial.emb hr hr')).maps.image_subset hx)
    have h₁ : x ∈ O := by_contra (fun z => disjoint_left.mp dis hx z)
    exact image_mono inside_subset (eq.ge ⟨h₀,h₁⟩)
  obtain ⟨U',D',S',hl,he⟩ := S.replace_tube T P G.capFace (a.base.comp (Radial.emb hr hr'))
    ((Radial.same_belt _ _).trans e) s
  obtain ⟨v',a'⟩ := a.shrink hr hr'
  have hv : v' '' belt = v '' belt := by
    have z (b : V → V) (j : V → V) (c : BranchedSource N b j q d) :
        j '' belt = N.pts ∩ q ⁻¹' (b '' belt) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨y,hy,rfl⟩
        have hz := Branched.fixes_belt (d := d) (by have := c.order; omega) hy
        exact ⟨inside_subset (c.lift.maps hy.1),y,hy,
          ((c.formula y hy.1).trans (congrArg b hz)).symm⟩
      · rintro x ⟨hx,hy⟩
        exact by_contra (fun hn => (c.away.maps ⟨hx,hn⟩).2 hy)
    rw [z _ _ a',z _ _ a,Radial.same_belt]
  exact ⟨U',D',S',v',hl,hv,a'.congr he⟩

variable {m : ℕ} {p : Fin m → ℕ} {U D : LinkData (Fin m)} {i : Fin m}

/-- Proposition 4.1 for a satellite specified by an axis in the literal
open complement, with arbitrary output coordinates, arbitrary branch
chart, and arbitrary closed source. All preimages refer to the original map. -/
theorem proposition_4_1_presented [NeZero d] (P : TheoremAInputs) (H : Branched.Inputs)
    (T : TubularUniqueness cap belt) (S : Presented K (axisWord p) U D)
    (round : M.pts = sphere 4) (hm : 2 ≤ m) (hp : ∀ k, 0 < p k)
    (h : Nonempty (K.ext.π ≃* Zed)) (e : u '' belt = D.L i)
    (a : BranchedSource N u v q d) :
    ∃ (f : V → V) (L : LinkData (SheetLabel i d)), IsDiff f N.pts (sphere 4) ∧
      (∀ k : {k // k ≠ i}, f '' (N.pts ∩ q ⁻¹' D.L k.val) = ⋃ j, L.L (j,k)) ∧
      CoveringLinkConclusion K p i d L := by
  obtain ⟨_,C,R,_,ec,_,_⟩ := S.adapt P.satellite.axis round
  obtain ⟨_,D',S',_,ed,_,a'⟩ := R.adapt_branch T P.recognition.link P.recognition.shapes
    (e.trans (congrFun ec i).symm) a
  obtain ⟨f,_,B,hf,_,_,he,_,_,c⟩ := proposition_4_1_source P H S' hm hp h a'
  rw [ed,ec] at he
  exact ⟨f,B.Λ,hf,he,c⟩

namespace Satellite

variable (S : Satellite K (axisWord p) U D) (P : TheoremAInputs) (H : Branched.Inputs)
    (T : TubularUniqueness cap belt) (hm : 2 ≤ m) (hp : ∀ j, 0 < p j) (h : Hypothesis11 K)

include S P H T hm hp h

theorem any_branch_iff (e : u '' belt = D.L i) (a : BranchedSource N u v q d) :
    SpannedSet N.pts (coveringSubset D.L i N.pts q) ↔ d ∣ p i := by
  obtain ⟨_,_,S',_,ed,_,a'⟩ := S.adapt_branch T P.recognition.link P.recognition.shapes e a
  have b := S'.covers_unlink_iff P H hm hp h a'
  rwa [ed] at b

theorem intrinsic_degrees (i : Fin m) : smoothUnlinkDegrees D.L i = unlinkDegrees D i := by
  ext d
  constructor
  · rintro ⟨N,u,v,q,e,a,b⟩
    exact (S.unlink_degrees P H hm hp h i d).mpr ⟨a.order,(S.any_branch_iff P H T hm hp h e a).mp b⟩
  · rintro ⟨N,v,q,a,b⟩
    exact ⟨N,D.u i,v,q,rfl,a,b⟩

theorem intrinsic_recovery (i : Fin m) :
    IsGreatest (insert 1 (smoothUnlinkDegrees D.L i)) (p i) := by
  rw [S.intrinsic_degrees P H T hm hp h i]
  exact S.recover_by_branching P H hm hp h i

end Satellite
end Brunnian
