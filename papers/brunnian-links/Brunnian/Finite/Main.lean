module

public import Brunnian.Finite.Standard
public import Brunnian.Finite.Sheets
public import Brunnian.Branched.Whiskers
public import Brunnian.Satellite.Criterion

/-!
# Corollary 3.4

The additional condition on the interior is an explicit argument to
one implication. The single-sheet and abelian-cover results use only
the two conditions in (1.1).
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits

/-- The optional stronger hypothesis in the second part of Corollary 3.4. -/
def NonstandardFiniteInteriors (A : Four) : Prop :=
  ∀ {I T : Four}, I.pts = int4 A.pts → ∀ p : Cover T I,
    p.FinitelySheeted → ¬ Diffeomorphic T.pts cylinder

variable {A M N T : Four} {ι : Type} {w : FreeGroup ι}

theorem Cover.all_obstruction (P : EssentialInputs) (hc : A.Compact) (bd : BoundaryIso A)
    (hs : NonstandardFiniteInteriors A) (a : Emb A M) (ha : Injective a.π)
    (p : Cover T M) (hp : p.FinitelySheeted) : ¬ FitsJ T := by
  let Q := P.lift
  obtain ⟨B,q,b,he,hπ,_⟩ := Cover.pullback_finite_index Q.covers a p (Cover.finite_index hp)
  obtain ⟨d,hd⟩ := p.finite_square hp q a b he
  have bd' := q.boundary hd Branched.complexSheets Branched.indexTheorem embedPullback Q.product bd
  obtain ⟨I,_,_,hi,_⟩ := Q.product.collar B
  obtain ⟨J,_,_,hj,_⟩ := Q.product.collar A
  obtain ⟨r,_,hr⟩ := q.on_interior hd hi hj
  have no := noEssential_of_nonstandard P (q.compact ⟨d,hd⟩ hc) bd'
    (hi ▸ hs hj r ⟨d,hr⟩)
  have hb : Injective b.π := by
    intro x y eq
    apply Q.covers.injective q
    apply ha
    change a.π.comp q.π x = a.π.comp q.π y
    rw [← hπ,MonoidHom.comp_apply,MonoidHom.comp_apply,eq]
  obtain ⟨e⟩ := bd'.cyclic Q.product
  exact no.obstructs b ⟨e zGen,fun h =>
    zGen_ne ((hb.comp e.injective) (h.trans (map_one (b.π.comp e.toMonoidHom)).symm))⟩

/-- All quantifiers on the covering are over connected smooth covers. -/
structure CoverConclusion (a : Emb A M) (w : FreeGroup ι) : Prop where
  essential : a.Essential
  injective : Injective a.π
  single : ∀ {T : Four} (p : Cover T M), p.FinitelySheeted → p.TrivialSheet a → ¬ FitsJ T
  all : NonstandardFiniteInteriors A →
    ∀ {T : Four} (p : Cover T M), p.FinitelySheeted → ¬ FitsJ T
  abelian : w ∈ commutator (FreeGroup ι) → ∀ {T : Four} (p : Cover T M),
    p.FinitelySheeted → p.Abelian → p.AllTrivial a ∧ ¬ FitsJ T

theorem cover_conclusion (P : EssentialInputs) (hc : A.Compact) (bd : BoundaryIso A)
    (ns : ¬ Diffeomorphic (int4 A.pts) cylinder) (a : Emb A M)
    (b : FreeGroup ι ≃* M.π) (e : Zed ≃* A.π) (he : a.π (e zGen) = b w)
    (hne : w ≠ 1) : CoverConclusion a w := by
  have no := noEssential_of_nonstandard P hc bd ns
  have hw : a.π (e zGen) ≠ 1 :=
    fun h => hne (b.injective (he.symm.trans (h.trans (map_one b).symm)))
  have ha := cyclic_injective_free a.π e b hw
  have h : a.Essential := ⟨e zGen,hw⟩
  refine ⟨h,ha,fun p _ => p.trivial_obstruction a no h,
    fun hs _ => Cover.all_obstruction P hc bd hs a ha,?_⟩
  intro hc' T p hp hχ
  have ht := p.abelian_trivial a Branched.continuousLift hp hχ b.toMonoidHom e hc' he
  exact ⟨ht,p.trivial_obstruction a no h ht.some⟩

/-- The literal embedding of E in all three models, including the map
of the common exterior into the surgered manifold. -/
theorem corollary_3_4 [Finite ι] {K : Tubed M} {U D : LinkData ι}
    (P : EssentialInputs) (Q : AxisInputs)
    (S : Satellite K w U D) (h : Hypothesis11 K) (hw : w ≠ 1) :
    ∃ (a : Emb K.ext D.X) (j : Emb D.X D.O) (k : Emb D.X D.Y),
      a.f = id ∧ j.f = id ∧ IsDiff k.f D.X.pts (drill handle D.Y.pts D.v) ∧
      LeftInvOn D.p k.f D.X.pts ∧ CoverConclusion a w ∧
      CoverConclusion (j.comp a) w ∧ CoverConclusion (k.comp a) w := by
  obtain ⟨b,_,a,e,ha,he⟩ := S.companion_group Q P.basis.surgery
    P.lift.cut h.2.1
  obtain ⟨j,hj,bj⟩ := D.in_open Q.link Q.shapes.capFace
  obtain ⟨k,bk,_,dk,lk⟩ := D.in_surgery P.basis.surgery Q.std
  have bd := h.boundary P.lift.cut
  exact ⟨a,j,k,ha,hj,dk,lk,cover_conclusion P K.compact bd h.2.2 a b e he hw,
    cover_conclusion P K.compact bd h.2.2 (j.comp a) (b.trans (j.equiv bj)) e
      (congrArg j.π he) hw,
    cover_conclusion P K.compact bd h.2.2 (k.comp a) (b.trans (k.equiv bk)) e
      (congrArg k.π he) hw⟩

/-- The comparison in the paragraph after Corollary 3.4, without any
restriction on the degree or marking of the cover on the standard side. -/
theorem CoverConclusion.different {a : Emb A M} (c : CoverConclusion a w)
    (u : StandardCovers N) (p : Cover T M) (hp : p.FinitelySheeted)
    (h : p.TrivialSheet a ∨ NonstandardFiniteInteriors A ∨
      (w ∈ commutator (FreeGroup ι) ∧ p.Abelian))
    {V : Four} (q : Cover V N) (hq : q.FinitelySheeted) :
    ¬ Diffeomorphic T.pts V.pts := by
  refine u.different ?_ q hq
  rcases h with h | h | ⟨hw,h⟩
  · exact c.single p hp h
  · exact c.all h p hp
  · exact (c.abelian hw p hp h).2

end Brunnian
