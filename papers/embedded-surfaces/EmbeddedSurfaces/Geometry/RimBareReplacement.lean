import EmbeddedSurfaces.Geometry.RimBlockCoordinates

/-! Untwisted replacement on an actual compact smooth source without a choice
of homological orientation. Disjoint blocks can be used successively. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
namespace EmbeddedSurfaces.Geometry.Rim.Bare
variable {S X : Type} [TopologicalSpace S] [ChartedSpace (Euclid 2) S] [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace X] [ChartedSpace (Euclid 4) X] [IsManifold (𝓡 4) ∞ X]
abbrev BlockChart (X : Type) [TopologicalSpace X] [ChartedSpace (Euclid 4) X] :=
  PartialDiffeomorph blockModel (𝓡 4) Block X ∞

variable (f : S → X) (B : BlockChart X) (k : LongArc)

def read (s : S) : Annulus := ((B.symm (f s)).1,(B.symm (f s)).2.1)

def replace (s : S) : X := by
  classical exact if f s ∈ B.target then B (annulusMap k.arc (read f B s)) else f s

theorem on_block {s : S} (hs : f s ∈ B.target) :
    replace f B k s = B (annulusMap k.arc (read f B s)) := by classical simp [replace,hs]

theorem off_block {s : S} (hs : f s ∉ B.target) : replace f B k s = f s := by classical simp [replace,hs]

variable (full : B.source = univ) (hf : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
  (meet : ∀ b, B b ∈ range f ↔ b.2.2=0)

include full hf meet in
private theorem core_eq {s : S} (hs : f s ∈ B.target) : f s = B (annulusMap straight (read f B s)) :=
  annulusOfBlock_compatible f hf B full meet hs

include full in
theorem preimage_after : (replace f B k) ⁻¹' B.target = f ⁻¹' B.target := by
  ext s
  change replace f B k s ∈ B.target ↔ f s ∈ B.target
  by_cases h : f s ∈ B.target
  · exact iff_of_true ((on_block f B k h).symm ▸ B.map_source (full ▸ mem_univ _)) h
  · simp [off_block f B k h, h]

include full in
theorem range_outside {x : X} (hx : x ∉ B.target) :
    x ∈ range (replace f B k) ↔ x ∈ range f := by
  constructor
  · rintro ⟨s,rfl⟩
    have hs : f s ∉ B.target := fun h => hx (by
      rw [on_block f B k h]
      exact B.map_source (full ▸ mem_univ _))
    exact ⟨s,(off_block f B k hs).symm⟩
  · rintro ⟨s,rfl⟩; exact ⟨s,off_block f B k hx⟩

include hf full meet in
theorem inside_image (b : Block) : B b ∈ range (replace f B k) ↔ b.2 ∈ range k.arc := by
  let a := annulusOfBlock f hf B full meet
  have hB (q : Block) : q ∈ B.source := full ▸ mem_univ _
  constructor
  · rintro ⟨s,hs⟩
    have hm : replace f B k s ∈ B.target := hs.symm ▸ B.map_source (hB b)
    have ho : f s ∈ B.target := (Set.ext_iff.mp (preimage_after f B k full) s).mp hm
    rw [on_block f B k ho] at hs
    exact ⟨(read f B s).2,congrArg Prod.snd (B.toPartialEquiv.injOn (hB _) (hB _) hs)⟩
  · rintro ⟨t,ht⟩
    let u : Annulus := (b.1,t)
    let s := a.symm u
    have hs : f s = B (annulusMap straight u) := annulusOfBlock_inverse f hf B full meet u
    refine ⟨s,?_⟩
    rw [on_block f B k (hs.symm ▸ B.map_source (hB _))]
    have hr : read f B s = u := a.right_inv (show u ∈ a.target from mem_univ u)
    rw [hr]
    exact congrArg B (Prod.ext rfl ht)

include hf full meet in
theorem injective : Injective (replace f B k) := by
  intro s t he
  have same : f s ∈ B.target ↔ f t ∈ B.target := by
    change s ∈ f ⁻¹' B.target ↔ t ∈ f ⁻¹' B.target
    rw [←preimage_after f B k full]
    exact (congrArg (· ∈ B.target) he).to_iff
  by_cases hs : f s ∈ B.target
  · have ht := same.mp hs
    rw [on_block f B k hs,on_block f B k ht] at he
    have eq := k.annulus_injective (B.toPartialEquiv.injOn (full ▸ mem_univ _) (full ▸ mem_univ _) he)
    exact hf.isEmbedding.injective ((core_eq f B full hf meet hs).trans
      ((congrArg (fun u => B (annulusMap straight u)) eq).trans (core_eq f B full hf meet ht).symm))
  · rw [off_block f B k hs,off_block f B k (mt same.mpr hs)] at he; exact hf.isEmbedding.injective he

private def support (B : BlockChart X) : Set X := (fun a : Annulus => B (annulusMap straight a)) '' (univ ×ˢ Icc (-1:ℝ) 1)

include full in
private theorem support_compact : IsCompact (support B) := by
  have hb : Continuous B := continuousOn_univ.mp (full ▸ B.contMDiffOn_toFun.continuousOn)
  apply (isCompact_univ.prod isCompact_Icc).image
  exact hb.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

include hf full meet in
private theorem off_support {s : S} (hs : f s ∉ support B) : replace f B k s=f s := by
  by_cases h : f s ∈ B.target
  · rw [on_block f B k h,core_eq f B full hf meet h]
    apply congrArg B
    apply k.annulus_agrees
    by_contra! ht
    exact hs ⟨read f B s,⟨mem_univ _,abs_le.mp ht.le⟩,(core_eq f B full hf meet h).symm⟩
  · exact off_block f B k h

include hf full meet in
private theorem local_model {s : S} (hs : f s ∈ B.target) :
    ∃ d : PartialDiffeomorph (𝓡 4) (𝓡 4) X X ∞, f s ∈ d.source ∧ replace f B k =ᶠ[𝓝 s] d ∘ f := by
  obtain ⟨c,hc,he⟩ := k.localForm (read f B s).2
  let d := (B.symm.trans (circleTimes c)).trans B
  have hB (q : Block) : q ∈ B.source := full ▸ mem_univ _
  refine ⟨d,?_,?_⟩
  · rw [core_eq f B full hf meet hs]
    change (_ ∈ B.target ∧ B.toPartialEquiv.symm (B _) ∈ (circleTimes c).source) ∧ _ ∈ B.source
    rw [B.left_inv (hB _)]
    exact ⟨⟨B.map_source (hB _),mem_univ _,hc⟩,hB _⟩
  · let a := annulusOfBlock f hf B full meet
    have hc' := (a.contMDiffOn_toFun.continuousOn.continuousAt (a.open_source.mem_nhds hs)).snd
    filter_upwards [a.open_source.mem_nhds hs,hc'.tendsto he] with t ht hk
    rw [on_block f B k ht]
    change B (annulusMap k.arc (read f B t)) = B (circleTimes c (B.toPartialEquiv.symm (f t)))
    rw [core_eq f B full hf meet ht,B.left_inv (hB _)]
    exact congrArg B (Prod.ext rfl hk)

include full hf meet in
theorem immersion [T2Space X] : IsImmersion (𝓡 2) (𝓡 4) ∞ (replace f B k) := by
  let hi := hf.isImmersion
  apply IsImmersionOfComplement.isImmersion (F := hi.complement)
  intro s
  by_cases hs : f s ∈ B.target
  · obtain ⟨d,hd,he⟩ := local_model f B k full hf meet hs
    exact (postcomposePartial hf.contMDiff.continuous (hi.isImmersionOfComplement_complement s) d hd).congr_of_eventuallyEq he.symm
  · have h0 : f s ∈ (support B)ᶜ := by
      rintro ⟨p,_,h⟩
      exact hs (h ▸ B.map_source (full ▸ mem_univ _))
    apply (hi.isImmersionOfComplement_complement s).congr_of_eventuallyEq
    filter_upwards [(hf.contMDiff.continuous.tendsto s) ((support_compact B full).isClosed.isOpen_compl.mem_nhds h0)] with t ht
    exact (off_support f B k full hf meet ht).symm

include full hf meet in
theorem embedding [CompactSpace S] [T2Space X] : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (replace f B k) :=
  ⟨immersion f B k full hf meet,((immersion f B k full hf meet).contMDiff.continuous.isClosedEmbedding
    (injective f B k full hf meet)).isEmbedding⟩

/-- Agreement with the oriented construction for any compatible annular chart. -/
theorem oriented_agreement {Y : ClosedOriented 4} {F : SurfaceIn Y} (c : Coordinates F) (arc : LongArc) :
    replace F.parametrization c.block arc = c.replaceMap arc := by
  funext s
  by_cases h : F.parametrization s ∈ c.block.target
  · have hs : s ∈ c.annulus.source := c.preimage_block ▸ h
    rw [on_block _ _ _ h,c.replace_on arc hs]
    have eq : read F.parametrization c.block s = c.annulus s := by
      unfold read
      rw [c.on_annulus s hs]
      change ((c.block.toPartialEquiv.symm (c.block _)).1,(c.block.toPartialEquiv.symm (c.block _)).2.1) = _
      rw [c.block.left_inv (c.block_source _)]
      rfl
    rw [eq]
  · have hs : s ∉ c.annulus.source := fun hs => h ((Set.ext_iff.mp c.preimage_block s).mpr hs)
    rw [off_block _ _ _ h,c.replace_off arc hs]

section List
variable {I : Type*} (blocks : I → BlockChart X) (arcs : I → LongArc)

/-- Process the given list from its head to its tail. -/
def iterate (f : S → X) (ids : List I) : S → X :=
  ids.foldl (fun prev i => replace prev (blocks i) (arcs i)) f

theorem iterate_cons (f : S → X) (i : I) (ids : List I) :
    iterate blocks arcs f (i::ids) = iterate blocks arcs (replace f (blocks i) (arcs i)) ids := rfl

theorem iterate_range_outside (f : S → X) (ids : List I)
    (full : ∀ i ∈ ids, (blocks i).source=univ) (x : X)
    (outside : ∀ i ∈ ids, x ∉ (blocks i).target) :
    x ∈ range (iterate blocks arcs f ids) ↔ x ∈ range f := by
  induction ids generalizing f with
  | nil => rfl
  | cons i ids ih =>
    rw [iterate_cons]
    exact (ih _ (fun j h => full j (List.mem_cons_of_mem _ h))
      (fun j h => outside j (List.mem_cons_of_mem _ h))).trans
      (range_outside f (blocks i) (arcs i) (full i (by simp)) (outside i (by simp)))

theorem iterate_off (f : S → X) (ids : List I) (s : S)
    (outside : ∀ i ∈ ids, f s ∉ (blocks i).target) : iterate blocks arcs f ids s=f s := by
  induction ids generalizing f with
  | nil => rfl
  | cons i ids ih =>
    rw [iterate_cons]
    have hi := off_block f (blocks i) (arcs i) (outside i (by simp))
    exact (ih _ (fun j h => hi ▸ outside j (List.mem_cons_of_mem _ h))).trans hi

/-- Replacing in one block preserves the full cylinder condition in every
disjoint block, including the exclusion of other sheets. -/
theorem next_meet (f : S → X) (i j : I) (fi : (blocks i).source=univ)
    (fj : (blocks j).source=univ) (disj : Disjoint (blocks i).target (blocks j).target)
    (old : ∀ b, blocks j b ∈ range f ↔ b.2.2=0) (b : Block) :
    blocks j b ∈ range (replace f (blocks i) (arcs i)) ↔ b.2.2=0 :=
  (range_outside f (blocks i) (arcs i) fi (fun h => Set.disjoint_left.mp disj h
    ((blocks j).map_source (fj ▸ mem_univ b)))).trans (old b)

/-- Successive local knot replacements give a single global smooth embedding
of the same compact source. All geometric hypotheses refer to the original
surface and the fixed ambient blocks. -/
theorem iterate_embedding [CompactSpace S] [T2Space X] (f : S → X) (ids : List I)
    (hf : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) (full : ∀ i ∈ ids, (blocks i).source=univ)
    (meet : ∀ i ∈ ids, ∀ b, blocks i b ∈ range f ↔ b.2.2=0)
    (disj : ids.Pairwise fun i j => Disjoint (blocks i).target (blocks j).target) :
    IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (iterate blocks arcs f ids) := by
  induction ids generalizing f with
  | nil => exact hf
  | cons i ids ih =>
    rw [iterate_cons]
    have full_i := full i (by simp)
    have full_tail := fun j (hj : j ∈ ids) => full j (List.mem_cons_of_mem i hj)
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp disj
    exact ih _ (embedding f _ _ full_i hf (meet i (by simp))) full_tail
      (fun j hj => next_meet blocks arcs f i j full_i (full_tail j hj) (head j hj)
        (meet j (List.mem_cons_of_mem i hj))) tail

/-- In every processed block the final image has precisely its prescribed
long-arc slice. Later replacements leave this whole block undisturbed. -/
theorem iterate_inside [CompactSpace S] [T2Space X] (f : S → X) (ids : List I)
    (hf : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f) (full : ∀ i ∈ ids, (blocks i).source=univ)
    (meet : ∀ i ∈ ids, ∀ b, blocks i b ∈ range f ↔ b.2.2=0)
    (disj : ids.Pairwise fun i j => Disjoint (blocks i).target (blocks j).target)
    (i : I) (hi : i ∈ ids) (b : Block) :
    blocks i b ∈ range (iterate blocks arcs f ids) ↔ b.2 ∈ range (arcs i).arc := by
  induction ids generalizing f with
  | nil => simp at hi
  | cons j ids ih =>
    rw [iterate_cons]
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp disj
    have full_j := full j (by simp)
    have full_tail := fun k (hk : k ∈ ids) => full k (List.mem_cons_of_mem j hk)
    rcases List.mem_cons.mp hi with rfl|hi
    · apply (iterate_range_outside blocks arcs _ ids full_tail _ _).trans
        (inside_image f _ _ full_j hf (meet _ (by simp)) b)
      intro k hk; exact Set.disjoint_left.mp (head k hk) ((blocks i).map_source (full_j ▸ mem_univ _))
    · exact ih _ (embedding f _ _ full_j hf (meet j (by simp))) full_tail
        (fun k hk => next_meet blocks arcs f j k full_j (full_tail k hk) (head k hk)
          (meet k (List.mem_cons_of_mem j hk))) tail hi

end List
end EmbeddedSurfaces.Geometry.Rim.Bare
