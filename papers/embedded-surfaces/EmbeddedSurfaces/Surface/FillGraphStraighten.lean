import EmbeddedSurfaces.Surface.FillCircleStraighten

/-! Simultaneous straightening on an actual embedded labelled circle graph.
The two possible directions on every circle determine finitely many endpoints
for isotopies of homeomorphisms of the entire graph. -/
noncomputable section
open Function Set Topology ContinuousMap
open scoped unitInterval
namespace EmbeddedSurfaces.Geometry.Labels.MarkedGraph
open MarkedCircle
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  (c : Fin n → C(C₁,X))

def support := ⋃ i, range (c i)

def point (i : Fin n) (z : C₁) : support c := ⟨c i z,mem_iUnion_of_mem i (mem_range_self z)⟩

private def glue : Fin n × C₁ → support c := fun p => point c p.1 p.2

private theorem glue_quotient : IsQuotientMap (glue c) := by
  apply IsQuotientMap.of_surjective_continuous
  · rintro ⟨x,h⟩
    obtain ⟨i,z,e⟩:=mem_iUnion.mp h
    exact ⟨(i,z),Subtype.ext e⟩
  · apply Continuous.subtype_mk
    exact continuous_prod_of_discrete_left.mpr (fun i => (c i).continuous)

/-- The circle overlaps occur only at zero and the antipode. Each pair
of distinct circles has at most one common physical point. -/
structure Marking : Prop where
  embedded : ∀ i, IsEmbedding (c i)
  based : ∀ i, ∃ j, j≠i ∧ ∃ w, c i 0=c j w
  anchors : ∀ {i j}, i≠j → ∀ {z w}, c i z=c j w → z=0 ∨ z=half
  unique : ∀ {i j}, i≠j → ∀ {z w z' w'}, c i z=c j w → c i z'=c j w' → c i z=c i z'

variable {c} (M : Marking c) (f : X ≃ₜ X) (keep : ∀ i, f '' range (c i)=range (c i))

omit [T2Space X] in
include keep in
private theorem invariant (i : Fin n) (x : X) : x∈range (c i) ↔ f x∈range (c i) := by
  conv_rhs => rw [←keep i,f.injective.mem_set_image]

private def onCircle (i : Fin n) : C₁≃ₜC₁ :=
  let e:=(M.embedded i).toHomeomorph
  (e.trans (f.subtype (invariant f keep i))).trans e.symm

private theorem onCircle_eval (i : Fin n) (z : C₁) :
    c i (onCircle M f keep i z)=f (c i z) := by
  let e:=(M.embedded i).toHomeomorph
  let v:range (c i):=⟨f (c i z),(invariant f keep i _).mp (mem_range_self _)⟩
  exact congrArg Subtype.val (e.apply_symm_apply v)

private theorem crossing {i j : Fin n} (diff : i≠j) {z w : C₁} (eqn : c i z=c j w) :
    onCircle M f keep i z=z := by
  apply (M.embedded i).injective
  exact M.unique diff (by rw [onCircle_eval M f keep,eqn,←onCircle_eval M f keep j]) eqn

private theorem based (i : Fin n) : onCircle M f keep i 0=0 := by
  obtain ⟨j,diff,w,h⟩:=M.based i; exact crossing M f keep diff.symm h

include M keep in
/-- The resulting isotopy is an isotopy on the graph itself. Its
endpoints on all physical points are explicitly identified. -/
theorem straighten :
    ∃ (sign : Fin n→Bool) (A : Family (⊤ : Subgroup (support c≃ₜsupport c))),
      (∀ i z, ((A.atTime 0).val (point c i z)).val=f (c i z)) ∧
      (∀ i z, (A.atTime 1).val (point c i z)=point c i (direction (sign i) z)) ∧
      (∀ t {i j : Fin n}, i≠j → ∀ {z w}, c i z=c j w →
        (A.atTime t).val (point c i z)=point c i z) := by
  classical
  choose b B h0 h1 hZ hH using fun i => MarkedCircle.straighten _ (based M f keep i)
  have fix (t : I) {i j} (d : i≠j) {z w} (e : c i z=c j w) : (B i |>.atTime t).val z=z := by
    rcases M.anchors d e with rfl|rfl
    · exact hZ i t
    · exact hH i (crossing M f keep d e) t
  let G:=glue c
  let q:=glue_quotient c
  let pre (x : support c) := (q.surjective x).choose
  have hp x : G (pre x)=x := (q.surjective x).choose_spec
  let V (t : I) (x : Fin n×C₁) := point c x.1 (((B x.1).atTime t).val x.2)
  have fiber (t : I) (p r : Fin n×C₁) (e : G p=G r) : V t p=V t r := by
    rcases p with ⟨i,z⟩; rcases r with ⟨j,w⟩
    have h : c i z=c j w := congrArg Subtype.val e
    by_cases d : i=j
    · subst j; rw [(M.embedded i).injective h]
    · change point c i _=point c j _
      rw [fix t d h,fix t (Ne.symm d) h.symm]; exact e
  let F (t : I) (x : support c) := V t (pre x)
  have hit (t : I) (p : Fin n×C₁) : F t (G p)=V t p := fiber t _ _ (hp _)
  have eval (t : I) (i : Fin n) (z : C₁) : F t (point c i z)=point c i (((B i).atTime t).val z) := hit t (i,z)
  have cont : Continuous (fun p : I×support c => F p.1 p.2) := by
    apply q.continuous_lift_prod_right
    change Continuous (fun p : I×(Fin n×C₁) => F p.1 (G p.2))
    simp_rw [hit]
    apply Continuous.subtype_mk
    let h : I×(Fin n×C₁) ≃ₜ Fin n×(I×C₁) :=
      (Homeomorph.prodAssoc _ _ _).symm.trans ((Homeomorph.prodCongr (Homeomorph.prodComm _ _) (Homeomorph.refl _)).trans (Homeomorph.prodAssoc _ _ _))
    have hc : Continuous (fun p : Fin n×(I×C₁) => c p.1 (((B p.1).atTime p.2.1).val p.2.2)) :=
      continuous_prod_of_discrete_left.mpr (fun i => (c i).continuous.comp (B i).forward)
    exact hc.comp h.continuous
  have bij (t : I) : Bijective (F t) := by
    constructor
    · intro x y
      obtain ⟨⟨i,z⟩,rfl⟩:=q.surjective x
      obtain ⟨⟨j,w⟩,rfl⟩:=q.surjective y
      change F t (point c i z)=F t (point c j w) → _
      rw [eval,eval]; intro e
      have e' := congrArg Subtype.val e
      by_cases d : i=j
      · subst j
        change c i (((B i).atTime t).val z)=c i (((B i).atTime t).val w) at e'
        rw [((B i).atTime t).val.injective ((M.embedded i).injective e')]
      · have hi := ((B i).atTime t).val.injective (fix t d e')
        have hj := ((B j).atTime t).val.injective (fix t (Ne.symm d) e'.symm)
        change point c i z=point c j w
        rw [←hi,←hj]; exact e
    · intro x; obtain ⟨⟨i,z⟩,rfl⟩:=q.surjective x
      exact ⟨point c i (((B i).atTime t).val.symm z),by rw [eval,Homeomorph.apply_symm_apply]; rfl⟩
  have : CompactSpace (support c) := q.surjective.compactSpace q.continuous
  let T:=Continuous.homeoOfEquivCompactToT2 (f:=Equiv.prodShear (Equiv.refl I) (fun t => Equiv.ofBijective (F t) (bij t))) (continuous_fst.prodMk cont)
  let A : Family (⊤ : Subgroup (support c≃ₜsupport c)) :=
    { atTime t:=⟨Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective (F t) (bij t)) (cont.comp (continuous_const.prodMk continuous_id)),Subgroup.mem_top _⟩
      forward:=cont
      backward:=continuous_snd.comp T.symm.continuous }
  refine ⟨b,A,?_,?_,?_⟩
  · intro i z; change (F 0 (point c i z)).val=_; rw [eval,h0]; exact onCircle_eval M f keep i z
  · intro i z; change F 1 (point c i z)=_; rw [eval,h1]
  · intro t i j d z w e; change F t (point c i z)=_; rw [eval,fix t d e]
end EmbeddedSurfaces.Geometry.Labels.MarkedGraph
#print axioms EmbeddedSurfaces.Geometry.Labels.MarkedGraph.straighten
