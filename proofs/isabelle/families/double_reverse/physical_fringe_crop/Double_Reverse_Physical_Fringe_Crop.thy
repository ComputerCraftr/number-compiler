theory Double_Reverse_Physical_Fringe_Crop
  imports Double_Reverse_Ordered_Temporal_Seams.Double_Reverse_Ordered_Temporal_Seams
    Double_Reverse_Temporal_Refinement.Double_Reverse_Reflected_SLP_Normalization
begin

text \<open>These are digit-order facts for an already authenticated packed
stage. The crop counts leading zero digits in the low-first packed chart.
They do not issue the stage or give a bound on acquiring it.\<close>

lemma reflected_packed_crop_parts:
  fixes cell prefix crop :: nat and rest digits :: "nat list"
  assumes nonzero: "cell \<noteq> 0"
    and digits_def: "digits = reflected_lsd_digits_of_cells (replicate prefix 0 @ cell # rest)"
    and crop_def: "crop = 2 * prefix + (if cell mod 10 = 0 then 1 else 0)"
  shows "length (takeWhile ((=) 0) digits) = crop"
    and "hd (drop crop digits) = (if cell mod 10 = 0 then cell div 10 else cell mod 10)"
    and "hd (drop crop digits) \<noteq> 0"
proof -
  have high: "cell div 10 \<noteq> 0" if low: "cell mod 10 = 0"
    using div_mult_mod_eq[of cell 10] low nonzero by auto
  have expanded: "digits = replicate (2*prefix) 0 @
      [cell mod 10, cell div 10] @ reflected_lsd_digits_of_cells rest"
    by (simp add: digits_def reflected_lsd_digits_of_cells_append
        reflected_lsd_digits_of_zero_cells)
  show "length (takeWhile ((=) 0) digits) = crop"
    using high by (cases "cell mod 10 = 0") (simp_all add: expanded crop_def takeWhile_append)
  show "hd (drop crop digits) = (if cell mod 10 = 0 then cell div 10 else cell mod 10)"
    using high by (cases "cell mod 10 = 0") (simp_all add: expanded crop_def)
  then show "hd (drop crop digits) \<noteq> 0" using high by auto
qed

theorem reflected_source_slp_exact_digit_crop:
  fixes source :: double_reverse_source_slp and width prefix suffix cell crop :: nat
    and cells digits :: "nat list"
  assumes edges: "reflected_slp_zero_edges source = (width, prefix, suffix)"
    and nonzero: "prefix \<noteq> width"
    and cells_def: "cells = double_reverse_source_slp_word source"
    and cell_def: "cell = cells ! prefix"
    and digits_def: "digits = reflected_lsd_digits_of_cells cells"
    and crop_def: "crop = 2 * prefix + (if cell mod 10 = 0 then 1 else 0)"
  shows "length (takeWhile ((=) 0) digits) = crop"
    and "hd (drop crop digits) = (if cell mod 10 = 0 then cell div 10 else cell mod 10)"
    and "hd (drop crop digits) \<noteq> 0"
proof -
  have summary: "reflected_cell_zero_edges cells = (width, prefix, suffix)"
    using edges reflected_slp_zero_edges_exact by (simp add: cells_def)
  have facts: "width = length cells" "prefix = length (takeWhile ((=) 0) cells)"
    using summary by (simp_all add: reflected_cell_zero_edges_def)
  have proper: "prefix < length cells"
    using facts nonzero length_takeWhile_le[of "((=) 0)" cells] by arith
  have same: "take prefix cells = takeWhile ((=) 0) cells"
    by (subst facts(2)) (rule takeWhile_eq_take[symmetric])
  have prefix_set: "\<forall>x\<in>set (take prefix cells). x = 0"
    using same by (auto dest: set_takeWhileD)
  have leading: "take prefix cells = replicate prefix 0"
    using replicate_length_same[OF prefix_set] proper by simp
  have first: "cell \<noteq> 0"
    using nth_length_takeWhile[of "((=) 0)" cells] proper facts(2)
    by (simp add: cell_def)
  have parts: "cells = replicate prefix 0 @ cell # drop (Suc prefix) cells"
    using id_take_nth_drop[OF proper] leading by (simp add: cell_def)
  have digits_parts: "digits = reflected_lsd_digits_of_cells
      (replicate prefix 0 @ cell # drop (Suc prefix) cells)"
    by (subst digits_def, subst parts, rule refl)
  note result = reflected_packed_crop_parts[OF first digits_parts crop_def]
  show "length (takeWhile ((=) 0) digits) = crop"
    by (rule result(1))
  show "hd (drop crop digits) = (if cell mod 10 = 0 then cell div 10 else cell mod 10)"
    by (rule result(2))
  show "hd (drop crop digits) \<noteq> 0"
    by (rule result(3))
qed

theorem reflected_source_slp_all_zero_crop:
  fixes source :: double_reverse_source_slp and width suffix :: nat and cells :: "nat list"
  assumes edges: "reflected_slp_zero_edges source = (width, width, suffix)"
    and cells_def: "cells = double_reverse_source_slp_word source"
  shows "reflected_lsd_digits_of_cells cells = replicate (2 * width) 0"
    and "length (takeWhile ((=) 0) (reflected_lsd_digits_of_cells cells)) = 2 * width"
proof -
  have summary: "reflected_cell_zero_edges cells = (width, width, suffix)"
    using edges reflected_slp_zero_edges_exact by (simp add: cells_def)
  have facts: "width = length cells" "width = length (takeWhile ((=) 0) cells)"
    using summary by (simp_all add: reflected_cell_zero_edges_def)
  have zeros: "\<forall>x\<in>set cells. x = 0"
    using reflected_cell_takewhile_full[of "((=) 0)" cells] facts by simp
  have cells: "cells = replicate width 0"
    using replicate_length_same[OF zeros] facts by simp
  show "reflected_lsd_digits_of_cells cells = replicate (2 * width) 0"
    by (simp only: cells reflected_lsd_digits_of_zero_cells)
  then show "length (takeWhile ((=) 0) (reflected_lsd_digits_of_cells cells)) = 2 * width"
    by simp
qed

theorem reflected_compiled_stage_exact_digit_crop:
  fixes source stage :: double_reverse_source_slp and multiplier order width prefix suffix cell crop :: nat
    and compiled :: "nat list"
  assumes m: "multiplier = 2 \<or> multiplier = 5"
    and decimal: "reflected_decimal (reflected_lsd_digits_of_cells
      (double_reverse_source_slp_word source))"
    and stage: "double_reverse_source_slp_word stage = reflected_slp_stage_word multiplier order source"
    and edges: "reflected_slp_zero_edges stage = (width, prefix, suffix)"
    and nonzero: "prefix \<noteq> width"
    and cell_def: "cell = double_reverse_source_slp_word stage ! prefix"
    and crop_def: "crop = 2 * prefix + (if cell mod 10 = 0 then 1 else 0)"
    and compiled_def: "compiled = reflected_compiled_word multiplier order
      (reflected_lsd_digits_of_cells (double_reverse_source_slp_word source))"
  shows "length (takeWhile ((=) 0) compiled) = crop"
    and "hd (drop crop compiled) = (if cell mod 10 = 0 then cell div 10 else cell mod 10)"
    and "hd (drop crop compiled) \<noteq> 0"
proof -
  have exact: "reflected_lsd_digits_of_cells (double_reverse_source_slp_word stage) = compiled"
    using stage reflected_slp_stage_word_compiled[OF m decimal, where order=order]
    by (simp add: compiled_def)
  note result = reflected_source_slp_exact_digit_crop[
    OF edges nonzero refl cell_def exact[symmetric] crop_def]
  show "length (takeWhile ((=) 0) compiled) = crop" by (rule result(1))
  show "hd (drop crop compiled) = (if cell mod 10 = 0 then cell div 10 else cell mod 10)"
    by (rule result(2))
  show "hd (drop crop compiled) \<noteq> 0" by (rule result(3))
qed

text \<open>The all-zero stage has no first nonzero digit. An issuer must
additionally establish that its stage
is the requested physical stage and supply the physical chart's parity and
orientation.\<close>

ML \<open>
  val checked = @{thms reflected_packed_crop_parts reflected_source_slp_exact_digit_crop
    reflected_source_slp_all_zero_crop reflected_compiled_stage_exact_digit_crop};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Untrusted physical fringe crop proof";
\<close>

end
