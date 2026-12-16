module

public import Brunnian.Cyclic.Closed
public import Brunnian.Branched.Source
public import Brunnian.Branched.Classify
public import Brunnian.Surgery.Closed
public import Brunnian.Basis.StandardLink

/-!
# Choices of representative of a connected cyclic cover

Two realizations with the same subgroup are smoothly equivalent compatibly
with their based maps. A framed surgery on either one transfers to the
other. The formulation quantifying over *all* sheets and lifts therefore
computes exactly the original existential predicate.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set Branched CoverGroups

variable {M T U : Four} {d : ℕ} {y : M.π} {χ : M.π →* CyclicGroup d}

/-- Equality of the actual based subgroups, not an unbased classification. -/
theorem Cover.same_subgroup (p : Cover T M) (q : Cover U M) (hp : p.Degree d)
    (hq : q.Degree d) (he : p.π.range = q.π.range) :
    ∃ a : Emb T U, IsDiff a.f T.pts U.pts ∧ EqOn (q.f ∘ a.f) p.f T.pts ∧ q.π.comp a.π = p.π := by
  have h := SmoothCoverOn.of_cover p hp
  have k := SmoothCoverOn.of_cover q hq
  obtain ⟨i,hi,bi⟩ := embedPullback (Emb.id M) q h p.induced (by
    change p.π.range = q.π.range.comap (MonoidHom.id _)
    rw [he]
    rfl)
  have eq : EqOn (q.f ∘ i.f) p.f T.pts := hi
  refine ⟨i,⟨i.emb,fun z hz => ?_⟩,eq,bi⟩
  exact saturated_square k h (u := id) (mapsTo_id _) i.emb.maps i.emb.inj hi z hz
    ⟨q.f z,k.maps hz,rfl⟩

/-- Move a framed neighborhood by a diffeomorphism, changing only the
identification of the drilled manifolds. -/
theorem CanOperate.move {x : T.π} (h : CanOperate T x) (a : Emb T U)
    (ha : IsDiff a.f T.pts U.pts) : CanOperate U (a.π x) := by
  obtain ⟨Y,u,v,r,hr,s,hY⟩ := h
  obtain ⟨g,hg,hl,_⟩ := ha.inverse_exists
  have k := s.old.post ha
  have hd : IsDiff g (U.pts \ (a.f ∘ u) '' int4 handle) (T.pts \ u '' int4 handle) := by
    apply hg.sdiff
    · exact (image_mono inside_subset).trans (k.maps ()).image_subset
    · rw [← image_comp]
      exact image_congr fun _ hz => hl (s.old.maps () (inside_subset hz))
  refine ⟨Y,a.f ∘ u,v,r ∘ g,hr.map a,⟨k,s.new,?_,?_⟩,hY⟩
  · simpa only [drill_single] using s.outside.comp hd
  · intro j z hz
    exact (congrArg r (hl (s.old.maps j (KnotUnits.seam_subset_handle hz)))).trans
      (s.seamEq j z hz)

theorem Cover.surgery_on_any_sheet (p : Cover T M) (q : Cover U M) (hd : 2 ≤ d)
    (hχ : χ y = Multiplicative.ofAdd 1) (hp : p.π.range = χ.ker)
    (hq : q.π.range = χ.ker) {x : T.π} {z : U.π} (hx : p.π x = y ^ d)
    (hz : IsConj (y ^ d) (q.π z)) (h : CanOperate T x) : CanOperate U z := by
  obtain ⟨a,ha,_,e⟩ := p.same_subgroup q (p.degree_of_character hd hχ hp)
    (q.degree_of_character hd hχ hq) (hp.trans hq.symm)
  have hx' : q.π (a.π x) = y ^ d := (DFunLike.congr_fun e x).trans hx
  exact (h.move a ha).conj (q.lifted_power_conjugate hd hχ hq hx' hz)

theorem detects_all_covers (W : Classifying.Whitney) (v : HOne M) (d : ℕ) :
    Detects M v d ↔ 2 ≤ d ∧ ∃ (y : M.π) (χ : M.π →* CyclicGroup d),
      BasisElement y ∧ Signed v (Group.Abelianization.of y) ∧ χ y = Multiplicative.ofAdd 1 ∧
      ∀ (T : Four) (p : Cover T M), p.π.range = χ.ker →
        p.Degree d ∧ ∀ x : T.π, IsConj (y ^ d) (p.π x) → CanOperate T x := by
  constructor
  · rintro ⟨hd,y,χ,b,hv,hχ,T,p,hp,x,hx,h⟩
    exact ⟨hd,y,χ,b,hv,hχ,fun _ q hq => ⟨q.degree_of_character hd hχ hq,
      fun _ hz => p.surgery_on_any_sheet q hd hχ hp hq hx hz h⟩⟩
  · rintro ⟨hd,y,χ,b,hv,hχ,h⟩
    let : NeZero d := ⟨by omega⟩
    have fi : χ.ker.FiniteIndex := ⟨by rw [character_index hχ]; exact NeZero.ne _⟩
    obtain ⟨T,p,_,hp⟩ := Classifying.classify W M χ.ker fi
    have hm : y ^ d ∈ p.π.range := hp.symm ▸ (powerLift hχ).property
    obtain ⟨x,hx⟩ := hm
    exact ⟨hd,y,χ,b,hv,hχ,T,p,hp,x,hx,(h T p hp).2 x (by rw [hx])⟩

end Brunnian
