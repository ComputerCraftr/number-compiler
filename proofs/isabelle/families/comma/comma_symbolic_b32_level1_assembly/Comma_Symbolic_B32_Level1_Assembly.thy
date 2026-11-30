theory Comma_Symbolic_B32_Level1_Assembly
  imports Comma_Symbolic_B32_Level1_Rows_45.Comma_Symbolic_B32_Level1_Rows_45
begin

local_setup \<open>fn lthy =>
let
  val ctxt = Local_Theory.target_of lthy;
  val owner = Comma_B32_Level1_Issuer.make ctxt "Comma_Symbolic_B32_Level1_Assembly"
    @{thm comma_guarded_b32_seed_level_zero} @{thm comma_guarded_b32_level_0}
    @{thm comma_b32_level0_receiver_vector_def};
  val receipts = @{thms
    comma_guarded_b32_level1_row_00 comma_guarded_b32_level1_row_01
    comma_guarded_b32_factored_row2_pilot comma_guarded_b32_level1_row_03
    comma_guarded_b32_level1_row_04 comma_guarded_b32_level1_row_05
    comma_guarded_b32_level1_row_06 comma_guarded_b32_level1_row_07
    comma_guarded_b32_level1_row_08 comma_guarded_b32_level1_row_09
    comma_guarded_b32_level1_row_10 comma_guarded_b32_level1_row_11
    comma_guarded_b32_level1_row_12 comma_guarded_b32_level1_row_13
    comma_guarded_b32_level1_row_14 comma_guarded_b32_level1_row_15
    comma_guarded_b32_level1_row_16 comma_guarded_b32_level1_row_17
    comma_guarded_b32_level1_row_18 comma_guarded_b32_level1_row_19
    comma_guarded_b32_level1_row_20 comma_guarded_b32_level1_row_21
    comma_guarded_b32_level1_row_22 comma_guarded_b32_level1_row_23
    comma_guarded_b32_level1_row_24 comma_guarded_b32_level1_row_25
    comma_guarded_b32_level1_row_26 comma_guarded_b32_level1_row_27
    comma_guarded_b32_level1_row_28 comma_guarded_b32_level1_row_29
    comma_guarded_b32_level1_row_30 comma_guarded_b32_level1_row_31
    comma_guarded_b32_level1_row_32 comma_guarded_b32_level1_row_33
    comma_guarded_b32_level1_row_34 comma_guarded_b32_level1_row_35
    comma_guarded_b32_level1_row_36 comma_guarded_b32_level1_row_37
    comma_guarded_b32_level1_row_38 comma_guarded_b32_level1_row_39
    comma_guarded_b32_level1_row_40 comma_guarded_b32_level1_row_41
    comma_guarded_b32_level1_row_42 comma_guarded_b32_level1_row_43
    comma_guarded_b32_level1_row_44 comma_guarded_b32_level1_row_45};
  val _ = if length receipts = 46 then () else error "Level1 needs 46 ordered row receipts";
  val exact = Comma_Proof_Profile.semantic_scope "Comma_Symbolic_B32_Level1_Assembly" "sparse-dyadic" NONE NONE
    "ordered-row-assembly" (fn _ => #assemble owner receipts);
  val (_,next) = Local_Theory.note ((Binding.name "comma_guarded_b32_level_1",[]),[exact]) lthy;
in next end
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level_1};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 ordered assembly"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
