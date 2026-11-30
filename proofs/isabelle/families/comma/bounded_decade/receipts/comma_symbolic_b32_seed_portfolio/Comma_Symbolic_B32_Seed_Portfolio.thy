theory Comma_Symbolic_B32_Seed_Portfolio
  imports Comma_Symbolic_B32_Dyadic.Comma_Symbolic_B32_First_Stop
    Comma_Symbolic_B32_Row_Square.Comma_Symbolic_B32_Row_Square
    Comma_Symbolic_B32_Seed_One.Comma_Symbolic_B32_Seed_One
    Comma_Symbolic_B32_Grouped_Class_Two.Comma_Symbolic_B32_Grouped_Class_Two
    Comma_Symbolic_B32_Grouped_Class_Three.Comma_Symbolic_B32_Grouped_Class_Three
    Comma_Symbolic_B32_Grouped_Class_Four.Comma_Symbolic_B32_Grouped_Class_Four
    Comma_Symbolic_B32_Grouped_Class_Five.Comma_Symbolic_B32_Grouped_Class_Five
    Comma_Symbolic_B32_Grouped_Class_Six.Comma_Symbolic_B32_Grouped_Class_Six
    Comma_Symbolic_B32_Grouped_Class_Seven.Comma_Symbolic_B32_Grouped_Class_Seven
    Comma_Symbolic_B32_Grouped_Class_Eight.Comma_Symbolic_B32_Grouped_Class_Eight
    Comma_Symbolic_B32_Grouped_Class_09.Comma_Symbolic_B32_Grouped_Class_09
    Comma_Symbolic_B32_Grouped_Class_10.Comma_Symbolic_B32_Grouped_Class_10
    Comma_Symbolic_B32_Grouped_Class_11.Comma_Symbolic_B32_Grouped_Class_11
    Comma_Symbolic_B32_Grouped_Class_12.Comma_Symbolic_B32_Grouped_Class_12
    Comma_Symbolic_B32_Grouped_Class_13.Comma_Symbolic_B32_Grouped_Class_13
    Comma_Symbolic_B32_Grouped_Class_14.Comma_Symbolic_B32_Grouped_Class_14
    Comma_Symbolic_B32_Grouped_Class_15.Comma_Symbolic_B32_Grouped_Class_15
    Comma_Symbolic_B32_Grouped_Class_16.Comma_Symbolic_B32_Grouped_Class_16
    Comma_Symbolic_B32_Grouped_Class_17.Comma_Symbolic_B32_Grouped_Class_17
    Comma_Symbolic_B32_Grouped_Class_18.Comma_Symbolic_B32_Grouped_Class_18
    Comma_Symbolic_B32_Grouped_Class_19.Comma_Symbolic_B32_Grouped_Class_19
    Comma_Symbolic_B32_Grouped_Class_20.Comma_Symbolic_B32_Grouped_Class_20
    Comma_Symbolic_B32_Grouped_Class_21.Comma_Symbolic_B32_Grouped_Class_21
    Comma_Symbolic_B32_Grouped_Class_22.Comma_Symbolic_B32_Grouped_Class_22
    Comma_Symbolic_B32_Grouped_Class_23.Comma_Symbolic_B32_Grouped_Class_23
    Comma_Symbolic_B32_Grouped_Class_24.Comma_Symbolic_B32_Grouped_Class_24
    Comma_Symbolic_B32_Grouped_Class_25.Comma_Symbolic_B32_Grouped_Class_25
    Comma_Symbolic_B32_Grouped_Class_26.Comma_Symbolic_B32_Grouped_Class_26
    Comma_Symbolic_B32_Grouped_Class_27.Comma_Symbolic_B32_Grouped_Class_27
    Comma_Symbolic_B32_Grouped_Class_28.Comma_Symbolic_B32_Grouped_Class_28
    Comma_Symbolic_B32_Grouped_Class_29.Comma_Symbolic_B32_Grouped_Class_29
    Comma_Symbolic_B32_Grouped_Class_30.Comma_Symbolic_B32_Grouped_Class_30
    Comma_Symbolic_B32_Grouped_Class_31.Comma_Symbolic_B32_Grouped_Class_31
    Comma_Symbolic_B32_Grouped_Class_32.Comma_Symbolic_B32_Grouped_Class_32
    Comma_Symbolic_B32_Grouped_Class_33.Comma_Symbolic_B32_Grouped_Class_33
    Comma_Symbolic_B32_Grouped_Class_34.Comma_Symbolic_B32_Grouped_Class_34
    Comma_Symbolic_B32_Grouped_Class_35.Comma_Symbolic_B32_Grouped_Class_35
    Comma_Symbolic_B32_Grouped_Class_36.Comma_Symbolic_B32_Grouped_Class_36
    Comma_Symbolic_B32_Grouped_Class_37.Comma_Symbolic_B32_Grouped_Class_37
    Comma_Symbolic_B32_Grouped_Class_38.Comma_Symbolic_B32_Grouped_Class_38
    Comma_Symbolic_B32_Grouped_Class_39.Comma_Symbolic_B32_Grouped_Class_39
    Comma_Symbolic_B32_Grouped_Class_40.Comma_Symbolic_B32_Grouped_Class_40
    Comma_Symbolic_B32_Grouped_Class_41.Comma_Symbolic_B32_Grouped_Class_41
    Comma_Symbolic_B32_Grouped_Class_42.Comma_Symbolic_B32_Grouped_Class_42
    Comma_Symbolic_B32_Grouped_Class_43.Comma_Symbolic_B32_Grouped_Class_43
    Comma_Symbolic_B32_Grouped_Class_44.Comma_Symbolic_B32_Grouped_Class_44
    Comma_Symbolic_B32_Grouped_Class_45.Comma_Symbolic_B32_Grouped_Class_45
begin

text \<open>Freeze the checked source receipts in source-class order before
running any dyadic joins.\<close>

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val zero = @{thm comma_source_phase_sym} OF
      [@{thm comma_source_phase_from_eq} OF [@{thm comma_guarded_class_zero_bad_row}]]
    val facts = [zero,
      @{thm comma_guarded_seed_one},
      @{thm comma_guarded_grouped_seed_2},
      @{thm comma_guarded_grouped_seed_3},
      @{thm comma_guarded_grouped_seed_4},
      @{thm comma_guarded_grouped_seed_5},
      @{thm comma_guarded_grouped_seed_6},
      @{thm comma_guarded_grouped_seed_7},
      @{thm comma_guarded_grouped_seed_8},
      @{thm comma_guarded_grouped_seed_9},
      @{thm comma_guarded_grouped_seed_10},
      @{thm comma_guarded_grouped_seed_11},
      @{thm comma_guarded_grouped_seed_12},
      @{thm comma_guarded_grouped_seed_13},
      @{thm comma_guarded_grouped_seed_14},
      @{thm comma_guarded_grouped_seed_15},
      @{thm comma_guarded_grouped_seed_16},
      @{thm comma_guarded_grouped_seed_17},
      @{thm comma_guarded_grouped_seed_18},
      @{thm comma_guarded_grouped_seed_19},
      @{thm comma_guarded_grouped_seed_20},
      @{thm comma_guarded_grouped_seed_21},
      @{thm comma_guarded_grouped_seed_22},
      @{thm comma_guarded_grouped_seed_23},
      @{thm comma_guarded_grouped_seed_24},
      @{thm comma_guarded_grouped_seed_25},
      @{thm comma_guarded_grouped_seed_26},
      @{thm comma_guarded_grouped_seed_27},
      @{thm comma_guarded_grouped_seed_28},
      @{thm comma_guarded_grouped_seed_29},
      @{thm comma_guarded_grouped_seed_30},
      @{thm comma_guarded_grouped_seed_31},
      @{thm comma_guarded_grouped_seed_32},
      @{thm comma_guarded_grouped_seed_33},
      @{thm comma_guarded_grouped_seed_34},
      @{thm comma_guarded_grouped_seed_35},
      @{thm comma_guarded_grouped_seed_36},
      @{thm comma_guarded_grouped_seed_37},
      @{thm comma_guarded_grouped_seed_38},
      @{thm comma_guarded_grouped_seed_39},
      @{thm comma_guarded_grouped_seed_40},
      @{thm comma_guarded_grouped_seed_41},
      @{thm comma_guarded_grouped_seed_42},
      @{thm comma_guarded_grouped_seed_43},
      @{thm comma_guarded_grouped_seed_44},
      @{thm comma_guarded_grouped_seed_45}]
    val issuer = Comma_Sparse_Levels.make ctxt "Comma_Symbolic_B32_Seed_Portfolio"
    val {seed,...} = #seed_equivalence issuer facts
    val (_,lthy') = Local_Theory.note ((Binding.name "comma_guarded_seed_rows",[]),facts) lthy
    val (_,lthy'') = Local_Theory.note ((Binding.name "comma_guarded_b32_seed_level_zero",[]),[seed]) lthy'
  in lthy'' end
\<close>

ML \<open>
structure Comma_B32_Native_Level =
struct
  fun publish k previous lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val session = "Comma_Symbolic_B32_Level_" ^ Int.toString k
      val equivalence = @{thm comma_guarded_b32_seed_level_zero}
      val seeds = (case strip_comb (HOLogic.dest_Trueprop (Thm.prop_of equivalence)) of
          (head,[relation,rows,actual]) =>
            if head aconv @{term "list_all2 :: (comma_guarded_row \<Rightarrow> comma_guarded_row \<Rightarrow> bool)
              \<Rightarrow> comma_guarded_row list \<Rightarrow> comma_guarded_row list \<Rightarrow> bool"}
              andalso relation aconv @{term comma_guarded_phase_equiv}
              andalso actual aconv @{term "comma_guarded_bad_levels 0"}
            then rows else error "Wrong B32 seed equivalence"
        | _ => error "Wrong B32 seed statement")
      val compiler = Comma_Sparse_Levels.make ctxt session
      val receipt = (case previous of
          NONE => if k = 0 then #base compiler seeds else error "Missing prior B32 level"
        | SOME preceding =>
            #advance (Comma_Sparse_Row_Square.make ctxt session false) seeds (k-1) preceding)
      val name = "comma_guarded_b32_level_" ^ Int.toString k
      val (_,lthy') = Local_Theory.note ((Binding.name name,[]),[receipt]) lthy
    in lthy' end
end
\<close>

ML \<open>
  val checked = @{thms comma_guarded_seed_rows comma_guarded_b32_seed_level_zero};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Exact source seed vector" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Exact source seed vector"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
