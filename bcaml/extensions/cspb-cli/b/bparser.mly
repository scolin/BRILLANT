/*
 $Id: bparser.mly 1231 2009-05-18 11:18:18Z scolin $ 
 */
  

%{
open Blast 
open Blast_mk
open Bbop 
open Error

exception End_expected of string


let thisdebug s = (Error.debug s ) ;;

let make_subst subst vend =
  match vend with
(*    Some(p) -> SubstPost(subst,p) *)
  | None -> subst
;;


let parse_error msg  =
  raise (Blast.Parse_error (Parsing.symbol_start (),msg))
    ;;
    
let expr2id = function 
    ExprId id -> id
  | ExprFunCall (ExprId id,[]) -> id
  | _ -> parse_error ("identifier expected")
    

let rec exprSequence_to_exprList es = [es]

let exprSequence_to_Nuplet es =
  match (exprSequence_to_exprList es) with
  | [x] -> x
  | [] -> failwith "exprSequence_to_Nuplet internal error\n"
  | l -> ExprNuplet l

let unclosed expected = parse_error  (expected^" expected")
%}
	
/*i*/	
%token EOF
	
%token <string>  B_operator
%token <string>  B_AT
%token <string>  B_NUMBER
%token <string>  B_STRING
%token <string>  B_IDENTIFIER
%token <string>  B_UPPERIDENT
%token <string>  B_CURLYOPEN
%token <string>  B_CURLYCLOSE
%token <string>  B_MACHINE      
%token <string>  B_CONSTRAINTS  
%token <string>  B_SEES 
%token <string>  B_SETS  
%token <string>  B_CONSTANTS    
%token <string>  B_CONCRETE_CONSTANTS
%token <string>  B_ABSTRACT_CONSTANTS
%token <string>  B_VISIBLE_CONSTANTS
%token <string>  B_HIDDEN_CONSTANTS
%token <string>  B_PROPERTIES   
%token <string>  B_INCLUDES     
%token <string>  B_PROMOTES     
%token <string>  B_EXTENDS      
%token <string>  B_USES 
%token <string>  B_VARIABLES    
%token <string>  B_CONCRETE_VARIABLES
%token <string>  B_ABSTRACT_VARIABLES
%token <string>  B_VISIBLE_VARIABLES
%token <string>  B_HIDDEN_VARIABLES
%token <string>  B_INVARIANT    
%token <string>  B_INITIALISATION       
%token <string>  B_LOCAL_OPERATIONS
%token <string>  B_OPERATIONS
%token <string>  B_EVENTS
%token <string>  B_REFINEMENT
%token <string>  B_REFINES      
%token <string>  B_IMPLEMENTATION       
%token <string>  B_IMPORTS      
%token <string>  B_DEFINITIONS
%token <string>  B_DefIdent
%token <string>  B_VALUES       
%token <string>  B_ASSERTIONS
%token <string>  B_or   
%token <string>  B_setminus
%token <string>  B_circ
%token <string>  B_not  
%token <string>  B_SKIP 
%token <string>  B_BEGIN        
%token <string>  B_POST
%token <string>  B_PRE  
%token <string>  B_IF   
%token <string>  B_THEN 
%token <string>  B_ELSIF        
%token <string>  B_ELSE
%token <string>  B_ASSERT       
%token <string>  B_ANY  
%token <string>  B_WHERE        
%token <string>  B_LET  
%token <string>  B_BE   
%token <string>  B_IN   
%token <string>  B_CHOICE       
%token <string>  B_OR   
%token <string>  B_SELECT       
%token <string>  B_WHEN 
%token <string>  B_CASE 
%token <string>  B_OF   
%token <string>  B_EITHER       
%token <string>  B_VAR  
%token <string>  B_WHILE        
%token <string>  B_DO   
%token <string>  B_VARIANT
%token <string>  B_NAT  
%token <string>  B_NATONE               
%token <string>  B_NATURAL              
%token <string>  B_NATURALONE
%token <string>  B_INT
%token <string>  B_INTEGER      
%token <string>  B_false
%token <string>  B_true
%token <string>  B_POW  
%token <string>  B_FIN  
%token <string>  B_POWONE       
%token <string>  B_FINONE
%token <string>  B_union        
%token <string>  B_inter        
%token <string>  B_UNION        
%token <string>  B_INTER        
%token <string>  B_id   
%token <string>  B_dom  
%token <string>  B_cod  
%token <string>  B_ran  
%token <string>  B_closure
%token <string>  B_closureone
%token <string>  B_card 
%token <string>  B_max  
%token <string>  B_min  
%token <string>  B_mod  
%token <string>  B_SIGMA        
%token <string>  B_PI   
%token <string>  B_seq  
%token <string>  B_iseq 
%token <string>  B_seqone
%token <string>  B_iseqone      
%token <string>  B_perm 
%token <string>  B_conc 
%token <string>  B_front        
%token <string>  B_tail 
%token <string>  B_first        
%token <string>  B_last 
%token <string>  B_size 
%token <string>  B_rev  
%token <string>  B_bool
%token <string>  B_END
%token <string>  B_minus
%token <string>  B_tilde
%token <string>  B_plus
%token <string>  B_power
%token <string>  B_concatseq
%token <string>  B_mul
%token <string>  B_div
%token <string>  B_egal
%token <string>  B_opdef
%token <string>  B_conjonction
%token <string>  B_less
%token <string>  B_greater
%token <string>  B_comma
%token <string>  B_semicolon
%token <string>  B_in
%token <string>  B_dollars
%token <string>  B_setin
%token <string>  B_equivalence
%token <string>  B_subset
%token <string>  B_notsubset
%token <string>  B_implies
%token <string>  B_strictsubset
%token <string>  B_notstrictsubset
%token <string>  B_notin
%token <string>  B_notequal
%token <string>  B_lessorequal
%token <string>  B_greaterorequal
%token <string>  B_partialfunc
%token <string>  B_relation
%token <string>  B_rel
%token <string>  B_fnc
%token <string>  B_relcomp
%token <string>  B_cartesianprod
%token <string>  B_totalfunc
%token <string>  B_partialfunc
%token <string>  B_totalsurject
%token <string>  B_partialsurject
%token <string>  B_totalinject
%token <string>  B_partialinject
%token <string>  B_partialbij
%token <string>  B_bijection
%token <string>  B_operationsig
%token <string>  B_simplesubst
%token <string>  B_CURLYOPEN
%token <string>  B_CURLYCLOSE
%token <string>  B_PARENOPEN
%token <string>  B_PARENCLOSE
%token <string>  B_BRACKOPEN
%token <string>  B_BRACKCLOSE
%token <string>  B_quoteident
%token <string>  B_parallelcomp
%token <string>  B_mapletorpair
%token <string>  B_domainrestrict
%token <string>  B_rangerestrict
%token <string>  B_domainsubstract
%token <string>  B_rangesubstract
%token <string>  B_overrideforward
%token <string>  B_overridebackward
%token <string>  B_relprod
%token <string>  B_preppendseq
%token <string>  B_appendseq
%token <string>  B_prefixseq
%token <string>  B_suffixseq
%token <string>  B_natsetrange
%token <string>  B_unionsets
%token <string>  B_intersectionsets
%token <string>  B_lambda
%token <string>  B_emptyset
%token <string>  B_seqempty
%token <string>  B_point
%token <string>  B_such
%token <string>  B_forall
%token <string>  B_exists
%token <string>  B_double_egal
%token <string>  B_MAXINT
%token <string>  B_MININT
%token <string>  B_prjone
%token <string>  B_prjtwo
%token <string>  B_garde 
%token <string>  B_succ 
%token <string>  B_pred  
%token <string>  B_become
%token <string>  B_becomesuch
%token <string>  B_quote
%token <string>  B_struct
%token <string>  B_rec

%token <string>  B_tree
%token <string>  B_btree
%token <string>  B_const
%token <string>  B_top
%token <string>  B_sons
%token <string>  B_prefix
%token <string>  B_postfix
%token <string>  B_sizet
%token <string>  B_mirror
%token <string>  B_rank
%token <string>  B_father
%token <string>  B_son
%token <string>  B_subtree
%token <string>  B_arity
%token <string>  B_bin
%token <string>  B_left
%token <string>  B_right
%token <string>  B_infix

%token <string>  B_BOOL

/*i*/	

%start amn substitution expression
%type <Blast.amn> amn
%type <Blast.substitution> substitution
%type <Blast.expr> expression ExprLevel0
%type <Blast.predicate> Pred PredLevel0


            /* Priorités */

%left B_prjone /*MG sans effet */
%left B_prjtwo /*MG sans effet */
%left B_setin  /*MG sans effet */

%left B_PARENOPEN
%left B_PARENCLOSE
		    
/* 10 */
		  %left B_such		  
/* 20 */		  
%left B_semicolon
%left B_simplesubst
%left B_parallelcomp

/* 30 */
%left B_double_egal

%left B_implies 
%left B_equivalence


/* 40 */
%left B_conjonction   
%left B_or            

/* 50 */
		  %left B_notequal 
		    %left B_equal

/* 60 */
%left B_in 


/* 80 */

		  %left B_prefix
		    
/* 100 */
		  %left B_suffixseq 
		    %left B_appendseq 
		    %left B_preppendseq 

/* 110 */
		  %left B_subset
%left B_notsubset 		     
%left B_notstrictsubset
%left B_strictsubset
		    
/* 115 */
%left B_comma 

		    
/* 125 */
%left B_relation 		    
%left B_partialfunc 
%left B_partialsurject 
%left B_partialinject 		    
%left B_totalinject
%left B_bijection
%left B_partialbij
		    %left B_totalfunc 
		    %left B_totalsurject 		    

		    
/* 130 */



            
/* 140 */
%left B_intersectionsets


            
/* 160 */
%left B_unionsets 
%left B_notin 
%left B_relprod
%left B_cartesianprod

		    %left B_mapletorpair
		    %left B_circ 
%left B_domainrestrict 
		    %left B_rangerestrict  
		    %left B_domainsubstract 
		    %left B_rangesubstract
		    %left B_overrideforward 
		    %left B_overridebackward 
		    
		    

		    %left B_relprodparallel
            
		    %left B_closure 
		    %left B_closure1
		    %left B_preppendeseq  
		  %left B_prefixseq

%left B_less 
%left B_lessorequal
		    %left B_greater
%left B_greaterorequal


            /* 170 */
%left B_natsetrange 

            /* 180 */
%left B_plus 
%left B_minus 

            /* 190 !!*/
                  %left B_mul  
		  %left B_mod  
		  %left B_div 

	    /* 200 */ 
		  %left B_power 
	    /* 220 */
%left B_tilde
%right B_point
		    
/* 250 */   


		  %left B_exists 
		  %left B_forall    
		  %left B_lambda    
		  %left B_quote  
            


  
  %% 

amn : 
  Entity EOF
  {$1}
  ;


Entity : 
  Machine              {$1}
| Refinement           {$1}
| Implementation       {$1}  
    ;
  
Machine : 
    B_MACHINE MchHead MchClauseList End       
    {Machine($2,$3)}
| B_MACHINE MchHead End      
    {Machine($2,[])}
    ;
  
Refinement : 
    B_REFINEMENT MchHead  Refines RefClauseList End    
    {Refinement($2,$3,$4)}
|  B_REFINEMENT MchHead  Refines End     
    {Refinement($2,$3,[])}
    ;


Implementation : 
    B_IMPLEMENTATION MchHead Refines ImpClauseList End  
    {Implementation($2,$3,$4)}
|  B_IMPLEMENTATION MchHead Refines End  
    {Implementation($2,$3,[])}
    ;
  
Refines : 
    B_REFINES Refined     
    {$2}
    ;

Refined : 
    MchName    
    {$1}
    ;

MchHead : 
    MachineName               
    {$1}
    ;

MachineName : 
    MchName B_PARENOPEN MchParams  B_PARENCLOSE    
    {($1, $3)}
| MchName                   
    {( $1, [] )}
    ;

MchName : 
    Identifier     
    {$1}
    ;

MchParams : 
    VariableList
    {$1}  
    ;


MchClauseList : 
    MchClauseList MchClause      
    {$1@[$2]}
| MchClause         
    {[$1]}
    ;

RefClauseList : 
    RefClauseList RefClause  
    {$1@[$2]}
| RefClause     
    {[$1]}
    ;

ImpClauseList : 
    ImpClauseList ImpClause  
    {$1@[$2]}
| ImpClause     
    {[$1]}
      ;

/* \parsersec{Machine} */
/* MRB 7.3 Machine */

MchClause : 
| Constraints         {$1}
| Sees                {$1}
| Includes            {$1}
| Promotes            {$1}
| Extends             {$1}
| Uses                {$1}
| Sets                {$1}
| Properties          {$1}
| Invariant           {$1}
| Assertions          {$1}
| Initialisation      {$1}
| Operations          {$1}
/* | Events	      {$1} */
| Definitions         {$1}
| Constants           {$1}
| ConstantsVisible    {$1}
| ConstantsHidden     {$1}
| ConstantsConcrete   {$1}
| ConstantsAbstract   {$1}
| Variables           {$1}
| VariablesConcrete   {$1}
| VariablesHidden     {$1}
| VariablesAbstract   {$1}
| VariablesVisible    {$1}
    ;

/* \parsersec{Refinement} */
/* MRB 7.3 Machine */

RefClause : 
| Sees                {$1}
| Includes            {$1}
| Promotes            {$1}
| Extends             {$1}
| Sets                {$1}
| Properties          {$1}
| Invariant           {$1}
| Assertions          {$1}
| Initialisation      {$1}
| Operations          {$1}
/* | Events	      {$1} */
| Definitions         {$1}
| Constants           {$1}
| ConstantsVisible    {$1}
| ConstantsHidden     {$1}
| ConstantsConcrete   {$1}
| ConstantsAbstract   {$1}
| Variables           {$1}
| VariablesHidden     {$1}
| VariablesConcrete   {$1}
| VariablesAbstract   {$1}
| VariablesVisible    {$1}

/*MRB Interdiction dans un raffinement */
| Constraints         {$1} 
| Uses                {$1} 
              ;

/* \parsersec{Implementation} */
/* MRB 7.4 Implantation */
ImpClause :
| Sees                {$1}
| Imports             {$1}
| Promotes            {$1}
| Extends             {$1}
| Sets                {$1}

| Properties          {$1}
| Values              {$1}
| Invariant           {$1}
| Assertions          {$1}
| Initialisation      {$1}
/* Local operations appear only in an implementation */
| LocalOperations     {$1}
| Operations          {$1}
/* | Events	      {$1} */

| Definitions         {$1}
| Variables           {$1}
| VariablesVisible    {$1}
| VariablesConcrete   {$1}
| Constants           {$1}
| ConstantsVisible    {$1}
| ConstantsConcrete   {$1}
    ;


/* 
\parsersec{Clauses} 
*/

/* 
\parsersubsec{CONSTRAINTS} 
*/

Constraints : 
    B_CONSTRAINTS Pred
    {Constraints $2}
    ;

/* 
\parsersubsec{INCLUDES} 
*/

Includes : 
    B_INCLUDES ImportedList
    {Includes($2)}
    ;

/* 
\parsersubsec{EXTENDS} 
*/

Extends : 
    B_EXTENDS ImportedList
    {Extends($2)}
    ;

/* 
\parsersubsec{IMPORTS} 
*/

Imports : 
    B_IMPORTS ImportedList
    {Imports($2)}
    ;

ImportedList : 
    ImportedList B_comma Imported
    {$1@[$3]}
| Imported
    {[$1]}
    ;

Imported : 
    ImplementationName  
    {$1}
    ; 


ImplementationName : 
    ImpName ImpParams  
    {($1,$2)}
| ImpName             
    {($1,[])}
    ;

ImpName : 
    PrefixMachineName           
    {$1}
| B_PARENOPEN ImpName B_PARENCLOSE
    {$2}
    ; 

ImpParams : ExprListParen {$1}
    ;


PrefixMachineNameList : 
    PrefixMachineNameList B_comma PrefixMachineName
    {$1@[$3]}
| PrefixMachineName
    {[$1]}
    ;

PrefixMachineName : 
    Identifier  {$1}
    ;

/* 
\parsersubsec{USES} 
*/

Uses : 
    B_USES  PrefixMachineNameList
    {Uses($2)}
    ;

/* 
\parsersubsec{PROMOTES} 
*/

Promotes : 
    B_PROMOTES PromotedList
    {Promotes($2)}
    ;

PromotedList : 
    PromotedList B_comma Promoted
    {$1@[$3]}
| Promoted    
    {[$1]}
    ;

Promoted : 
    Identifier {$1}
    ;

/* 
\parsersubsec{SEES} 
*/

Sees : 
    B_SEES SeenList
    {  
      thisdebug "Checking SEES" ; 
      Sees($2)
    }
    ;

SeenList : 
    SeenList B_comma Seen
    {$1@[$3]}
| Seen                
    {[$1]}
    ;
  
Seen : 
    PrefixMachineName                
    {$1}
| B_PARENOPEN Seen B_PARENCLOSE
    {$2}
    ;

/* 
\parsersubsec{SETS} 
*/

Sets : 
    B_SETS SetList
    {  thisdebug "Checking SETS" ; Sets($2)}
    ;

/* 
\parsersubsec{CONSTANTS} 
*/

Constants : 
    B_CONSTANTS ConstantList
    {ConstantsConcrete($2)}
    ;

ConstantsVisible : 
    B_VISIBLE_CONSTANTS ConstantList
    {ConstantsConcrete($2)}
    ;

ConstantsHidden : 
    B_HIDDEN_CONSTANTS ConstantList
    {ConstantsHidden($2)}
    ;

ConstantsAbstract :  
    B_ABSTRACT_CONSTANTS VariableList
    {ConstantsAbstract($2)}
    ; 

ConstantsConcrete :  
    B_CONCRETE_CONSTANTS VariableList
    {ConstantsConcrete($2)}
    ; 

/* 
\parsersubsec{PROPERTIES} 
*/

Properties : 
    B_PROPERTIES Pred
    {  thisdebug "Checking PROPERTIES" ;  Properties($2)}
    ;

/* 
\parsersubsec{VARIABLES} 
*/

Variables :  
    B_VARIABLES VariableList
    {VariablesAbstract($2)}
    ;

VariablesHidden   :  
    B_HIDDEN_VARIABLES VariableList
    {VariablesHidden($2)}
    ;

VariablesVisible   :  
    B_VISIBLE_VARIABLES VariableList
    {VariablesConcrete($2)}
    ;

VariablesConcrete  :  
    B_CONCRETE_VARIABLES VariableList
    {VariablesConcrete($2)}
    ;

VariablesAbstract :  
    B_ABSTRACT_VARIABLES VariableList
    {VariablesAbstract($2)}
    ; 

/* 
\parsersubsec{VARIANT} 
*/

Invariant : 
    B_VARIANT ExprLevel0
    {Variant($2)}

    ;
/* 
\parsersubsec{INVARIANT} 
*/

Invariant : 
    B_INVARIANT InvariantPredicate
    {
      thisdebug "Checking INVARIANT" ;
      Invariant($2) 
    }
    ;

InvariantPredicate : 
    Pred       
    {$1}
    ;

/* 
\parsersubsec{ASSERTIONS} 
*/

Assertions : 
    B_ASSERTIONS AssertionList
    {
      thisdebug "Checking Assertions" ;
      Assertions($2)
    }
    ;

AssertionList : 
    AssertionList B_semicolon Pred
    {$1@[$3]}
| Pred
    {[$1]}
    ;

/* 
\parsersubsec{INITIALISATION} 
*/

Initialisation : 
    B_INITIALISATION Substitution
    {
      thisdebug "Checking INITIALISATION" ;
      Initialisation($2)
    }
    ;

/* 
\parsersubsec{EVENTS} 
*/
/*
Events : 
    B_EVENTS EventList
    {Events($2)}
    ;
	    
EventList : 
    EventList B_semicolon Event
    {$1@[$3]}
| Event           
    {[$1]}
    ;
*/
/* 
\parsersubsec{OPERATIONS (normal, and local)} 
*/

LocalOperations :
    B_LOCAL_OPERATIONS OperationList
    {
      thisdebug "Checking LOCAL_OPERATIONS" ;
      LocalOperations($2)
    }
    ;
	    

Operations : 
    B_OPERATIONS OperationList
    {
      thisdebug "Checking OPERATIONS" ;
      Operations($2)
    }
    ;
	    
OperationList : 
    OperationList B_semicolon Operation
    {$1@[$3]}
| Operation           
    {thisdebug "Cheking op." ; [$1]}

/* | {[]}  La liste des opérations peut être vide ... ? */
    ;
	    
Definitions : 
    B_DEFINITIONS DefList
    {  thisdebug "Checking DEFS" ;  Definitions($2)}
    ;

DefList : 
    DefList  B_semicolon Definition
    {$1@[$3]}
| Definition    
    {[$1]}
    ;

Definition : 
    DefHead B_double_egal DefBody
    {
      thisdebug "Checking Def" ; 
     let (name,params) = $1
     in Def(name,params,$3)
   } 
| B_STRING 
    {FileDef($1)}  
    ;
  
DefBody :  
| ExprParen
    {ExprDefBody($1)}
| SubstDelimited 
    {SubstDefBody($1)}
| PredParen
    {PredDefBody($1)}
    ;


DefHead : 
    Identifier   
    {($1, [])}
| Identifier  B_PARENOPEN DefParams ParenClose  
    {($1, $3)}
    ;

DefParams : 
    VariableList     
    {$1}
    ;

Values : 
    B_VALUES ValuationList 
    {Values($2)}
    ;

ValuationList : 
    ValuationList B_semicolon Valuation     
    {$1@[$3]}
| Valuation   
    {[$1]}
    ;

Valuation : 
    VarSimple B_egal ExprLevel0 
    {($1,$3)}
    ;

SetList : 
    SetList SetSep Set       
    {$1@[$3]}
| Set                         
    {[$1]}
    ;
    
SetSep : 
| B_semicolon     {$1} 
| B_comma         {$1}
    ;
  
Set : 
    SetName SetDef B_CURLYOPEN ElementList B_CURLYCLOSE       
    {SetEnumDec($1,$4)}
/*MG
| SetName SetDef SetRecords
    {SetRecordsDec($1,$3)}
*/
| SetName                     
    {SetAbstDec($1)}
    ;
/*MG  
SetRecords : 
    Structure
    {match $1 with
      RecordsWithField(l) -> l
    | _ -> []}
    ;
*/
SetDef : 
    B_egal         
    {$1}
    ;


SetName : 
  Identifier {$1}
    ;
      
ElementList : 
    VarSimpleList
    {$1}
    ;
      
ConstantList : 
    ConstantList B_comma Constant    
    {$1@[$3]}
| Constant            
    {[$1]}
    ;

VariableList : 
    VariableList B_comma Variable    
    {$1@[$3]}
| Variable            
    {[$1]}
    ;

Variable : VarSimple {$1} ;

/* MG B' */

Variable : VarSimple B_in Btype {$1} ;

Constant : 
    PrefixVarSimple           
    {$1}
|   PrefixVarSimple B_in Btype
    {$1}
    ;

Identifier :  
    B_IDENTIFIER      
    {Blast_mk.mk_Id $1}
    ;

VarSimple : 
|   Identifier                       {$1}
    ;


VarSimpleList : 
| VarSimpleList B_comma VarSimple    {$1@[$3]}
| VarSimple                          {[$1]}
    ;


PrefixVarSimpleList : 
    PrefixVarSimpleList B_comma PrefixVarSimple
    {$1@[$3]}
| PrefixVarSimple
    {[$1]}
    ;

/* SC : avec les nouveaux identificateurs du bcg, il n'y a plus de
  varsimple, tout est géré au niveau de modules.ml. Il faudra donc
  changer le nom des règles. Je modifie le moins possible pour qu'on
  s'y retrouve plus tard */
PrefixVarSimple : 
| VarSimple {$1}
| B_PARENOPEN Identifier B_PARENCLOSE
    {$2}
    ;


Operation : 
    OperSig OperDef OperBody    
    {let (name,params_out,params_in) = $1
    in
    (name,params_out,params_in,$3)}
    ;
/*
Event : 
    EventSig EventDef EventBody    
    {let (name,params_in) = $1
    in
    (name,params_in,$3)}
    ;

EventSig : DefHead {$1} ;
*/

OperBody : 
    SubstLevel1 {$1}         
/*MG NON !   Substitution             {$1} */
    ;
/*
EventBody : 
    SubstLevel1          
    {$1}
    ;
  */
OperDef : 
    B_egal        
    {$1}
    ;
/*
EventDef : 
    B_egal        
    {$1}
    ;
*/
OperSig : 
    VariableList B_operationsig DefHead
    {let (name,paramsOut) = $3 in (name,$1,paramsOut)}
| DefHead
    {let (name,paramsOut) = $1 in (name,[],paramsOut)}
    ;

/*
\parsersec{Substitutions}
*/


SimpleFunCall : 
| PrefixVarSimple                     {($1,[])}
| PrefixVarSimple ExprListParen       {($1,$2)}
| B_PARENOPEN SimpleFunCall  B_PARENCLOSE     {$2}
    ;
  

FunCall :
| PrefixVarSimple
    {(ExprId($1),[])}
| PrefixVarSimple ExprListParen
    {(ExprId($1),$2)}
| FunCall ExprListParen
    {let (f,l) = $1 in (ExprFunCall(f,l),$2)}
    ;
      
Var : 
| FunCall		
    {
     match $1 with
       ((ExprId _) as id,[]) -> id
     | f,[] -> f
     | f,l -> ExprFunCall(f,l)
   }
/*MG
| RecordField		
    {ExprRecords($1)}
*/
    ;
  
VarFunCall : 
| PrefixVarSimple ExprListParen     
    {(ExprId $1,$2)}
| FunCall ExprListParen               
    {(let (f,l) = $1 in ExprFunCall(f,l),$2)}
    ;       
  
/*  regroupement des formes debutant par VarList */

AffectMultiple : 
| PrefixVarSimpleList B_in PredParen
    {SubstBecomeSuch($1,$3)}

/* MRB 6.16 Substitution Appel d'operation */
| PrefixVarSimpleList B_operationsig SimpleFunCall
    {let (f,l) = $3 in SubstOperCall($1,f,l)}

/* MRB 6.3 Substitution Devient Egal */
/* a,b,c := e1,e2,e3 */
| PrefixVarSimpleList  B_simplesubst ExprList
    {SubstSetEqualIds($1,$3)}

/* MRB 6.3 Substitution Devient Egal */
/* f(x) := e */
| VarFunCall  B_simplesubst ExprLevel0
    {let (f,l) = $1 in SubstSetEqualFun(f,l,$3)}
/*MG
| RecordField  B_simplesubst ExprLevel0
    {SubstSetEqualRecords($1,$3)}
*/
    ;

substitution : 
    Substitution 
    {thisdebug "Checking subst." ; $1}
    ;
  
Substitution : 
/* Corps d'opérations */
| SubstLevel1         {$1}

/* Ne peuvent pas être corps d'opération reduce/reduce */ 
| SubstSequence       {$1} 
| SubstParallel       {$1} /* MRB 6.15 Substitution Simultanee */

    ;


SubstLevel1 : 
| SubstDelimited   {$1} 
| SubstSetIn       {$1}
| AffectMultiple   {$1}
| SimpleFunCall    
    {
     let (f,l) = $1 in 
     SubstOperCall([],f,l)
   }
    ;

/* SubstDelimited are used for definition bodies */  
SubstDelimited :
/*i | SubstPost        {$1} i*/
| SubstBlock       {$1}
| SubstPre         {$1}
| SubstIf          {$1}
| SubstChoice      {$1}
| SubstSelect      {$1}
| SubstCase        {$1}
| SubstVar         {$1}
| SubstAny         {$1}
| SubstLet         {$1}
| SubstWhile       {$1}
| SubstAssert      {$1}
| SubstSkip        {$1}
    ;

/* \parsersubsec{Sequence} */

  SubstSequence : 
    Substitution B_semicolon Substitution   
    {SubstSequence($1,$3)}
    ; /* MRB 6.15 Substitution Sequence */
  
/* \parsersubsec{SetIn} */

  SubstSetIn : 
    PrefixVarSimpleList B_setin ExprLevel0
    {SubstSetIn($1,$3)}
    ;

/* \parsersubsec{Block} */
  
  SubstBlock : 
    Begin Substitution SubstEnd         
    {make_subst (SubstBlock($2)) $3}
    ; /* MRB 6.1 Substitution Bloc */

 /* \parsersubsec{Skip} */ 

  SubstSkip : 
    B_SKIP              
    {SubstSkip}
    ; /* MRB 6.2 Substitution Identite */

 /* \parsersubsec{Pre} */ 

SubstPre : 
    B_PRE Pred Then Substitution SubstEnd      
    {make_subst (SubstPrecondition($2,$4)) $5}
    ; /* MRB 6.4 Substitution Precondition */

/* \parsersubsec{Assert} */

SubstAssert : 
    B_ASSERT Pred Then Substitution End   
    {SubstAssertion($2,$4)}
    ; /* MRB 6.5 Substitution Assert(ion) */

 /* \parsersubsec{Choice} */ 

SubstChoice : 
    B_CHOICE  OrPart  End   
    {SubstChoice($2)}
    ;
  
OrPart : 
| OrPart B_OR Substitution           {$1@[$3]}
| Substitution                       {[$1]}
    ; /* MRB 6.6 Substitution Choix borne */
  
  
  /* \parsersubsec{IfThenElse} */ 

SubstIf :
| B_IF ThenPart B_ELSE Substitution SubstEnd       
    {make_subst (SubstIf($2,Some($4))) $5}
| B_IF ThenPart End         
    {SubstIf($2,None)}
    ;
  
  ThenPart : 
    ThenPart B_ELSIF Pred Then Substitution    
    {$1@[($3,$5)]}    
| Pred Then Substitution    
    {[($1,$3)]}
    ;/* MRB 6.7 Substitution IfThenElse */
  
 /* \parsersubsec{Select} */ 

  SubstSelect : 
    B_SELECT SelectPart B_ELSE Substitution  SubstEnd     
    {make_subst (SubstSelect($2,Some($4))) $5}
| B_SELECT SelectPart  SubstEnd           
    {make_subst (SubstSelect($2,None)) $3}
    ;
  
  SelectPart : 
    SelectPart B_WHEN Pred Then Substitution         
    {$1@[($3,$5)]}
| Pred Then Substitution    
    {[($1,$3)]}
    ; /* MRB 6.8 Substitution Select */
  
 /* \parsersubsec{Case} */ 

  SubstCase : 
    B_CASE ExprLevel0 B_OF B_EITHER CasePart End SubstEnd
    {make_subst (SubstCase($2,$5,None)) $7}      
| B_CASE ExprLevel0 B_OF B_EITHER CasePart B_ELSE Substitution End End
    {SubstCase($2,$5,Some($7))}     
    ;
  
  CasePart : 
    CasePart B_OR ExprList Then Substitution   
    {$1@[($3,$5)]}
| ExprList Then Substitution        
    {[($1,$3)]}
    ; /* MRB 6.9 Substitution Case */
  
 /* \parsersubsec{Any} */ 
  
SubstAny : 
    B_ANY VariableList B_WHERE Pred Then Substitution SubstEnd   
    {make_subst (SubstAny($2,$4,$6)) $7}
    ; /* MRB 6.10 Substitution Choix non borne */

 /* \parsersubsec{Let} */ 

SubstLet : 
    B_LET VariableList B_BE PredLetList B_IN Substitution End         
    {SubstLet($2,$4,$6)}
    ;
  
PredLetList : 
    PredLetList B_conjonction PredLet
    {mk_PredBin And $1 $3}
| PredLet
    {$1}
    ; 
  
PredLet : 
    Identifier B_egal ExprLevel0
    {mk_PredAtom Equal (ExprId($1)) $3}
    ; /* MRB 6.11 Substitution Definition locale */

  /* \parsersubsec{Var} */ 
  /* MRB 6.14 Substitution Variable locale */ 
SubstVar : 
    B_VAR VarSimpleList B_IN Substitution End          
    {SubstVar($2,$4)}
    ; 


  /* \parsersubsec{While} */ 
  /* MRB 6.17 Substitution Tant que */ 
SubstWhile : 
| B_WHILE Pred 
    B_DO Substitution 
    B_INVARIANT Pred
    B_VARIANT ExprLevel0 
    SubstEnd
    {make_subst (SubstWhile($2,$4,$8,$6)) $9}
| B_WHILE Pred
    B_DO Substitution 
    B_VARIANT ExprLevel0 
    B_INVARIANT Pred
    SubstEnd  
    {make_subst (SubstWhile($2,$4,$6,$8)) $9}
    ; 

/* \parsersubsec{SubstEnd} */

SubstEnd :
| B_END {None}
| B_POST Pred B_END {Some($2)}
;

/* \parsersubsec{Parallel} */
 /* MRB 6.18 Substitution Simultanee */
SubstParallel : 
    Substitution B_parallelcomp Substitution
    {SubstParallel($1,$3)}
    ;

/*
\parsersec{Expressions}\label{gc:expressions}
*/

expression : 
    ExprLevel0 {$1} 
    ;
  
Pred : 
    PredLevel0    {$1}
    ;
  
PredLevel0 : 
| PredImplies    {$1}
| PredLevel1     {$1}
    ;
  
PredImplies : 
    PredLevel0 B_implies PredLevel1
    {mk_PredBin Implies $1 $3}
    ;
  
PredLevel1 : 
| PredAnd          {$1}
| PredOr           {$1}
| PredLevel2       {$1}

    ;
      
PredAnd : 
    PredLevel1 B_conjonction PredLevel2
    {mk_PredBin And $1 $3}
    ;
  
PredOr : 
    PredLevel1 B_or PredLevel2
    {mk_PredBin Ou $1 $3}
    ;


PredLevel2 : 
| SetMembership    {$1}
| PredEqual        {$1}
| PredEquiv        {$1}
| PredLevel3       {$1}
    ;

SetMembership : 
  ExprLevel0  B_in  ExprLevel0 
    {mk_PredAtom In (exprSequence_to_Nuplet $1) $3}

/*i
MG x,y,z : P par analogie avec x,y,z := E !! 
  PrefixVarSimpleList  B_in  ExprLevel0 
    {mk_PredAtom In  (ExprNuplet(List.map mk_ExprId $1)) $3}
i*/
    ;
  
PredEqual : 
    ExprLevel0 B_egal ExprLevel0
    {mk_PredAtom Equal $1 $3}
    ;

PredEquiv : 
    PredLevel2 B_equivalence PredLevel3
    {mk_PredBin Equiv $1 $3}
    ;


PredLevel3 :
| Subset            {$1}
| NotSubset         {$1}
| StrictSubset      {$1}
| NotStrictSubset   {$1}
| NotSetMembership  {$1}
| PredNotEqual      {$1}
| LessThan          {$1}
| LessThanEqual     {$1}
| GreaterThan       {$1}
| GreaterThanEqual  {$1}
| PredNot           {$1}
| PredForAll        {$1}
| PredExists        {$1}
| PredParen         {PredParen($1)} 

    ;

Subset : 
    ExprLevel0 B_subset ExprLevel0
    {mk_PredAtom SubSet $1 $3}
    ;
  
NotSubset : 
    ExprLevel0 B_notsubset ExprLevel0
    {mk_PredAtom NotSubSet $1 $3}
    ;
  
StrictSubset : 
    ExprLevel0 B_strictsubset ExprLevel0
    {mk_PredAtom StrictSubSet $1 $3}
    ;

NotStrictSubset : 
    ExprLevel0 B_notstrictsubset ExprLevel0
    {mk_PredAtom NotStrictSubSet $1 $3}
    ;

NotSetMembership : 
    ExprLevel0 B_notin ExprLevel0
    {mk_PredAtom NotIn (exprSequence_to_Nuplet $1) $3}
    ;
       
PredNotEqual : 
    ExprLevel0 B_notequal ExprLevel0
    {mk_PredAtom NotEqual $1 $3}
    ;

LessThan : 
    ExprLevel0 B_less ExprLevel0
    {mk_PredAtom Less $1 $3}
    ;

LessThanEqual : 
    ExprLevel0 B_lessorequal ExprLevel0
    {mk_PredAtom LessEqual $1 $3}
    ;

GreaterThan : 
    ExprLevel0 B_greater ExprLevel0   
    {mk_PredAtom Greater $1 $3}
    ;

GreaterThanEqual : 
    ExprLevel0 B_greaterorequal ExprLevel0
    {mk_PredAtom GreaterEqual $1 $3}
    ;

PredNot : 
    B_not PredLevel3
    {mk_PredNegation $2}
    ;

PredForAll : 
    B_forall VarSimpleList B_point PredParen
    {PredForAll($2,$4)}
| B_forall BrackVarSimpleList B_point PredParen
    {PredForAll($2,$4)}
    ;
       
PredExists : 
    B_exists VarSimpleList B_point PredParen        
    {PredExists($2,$4)}
| B_exists BrackVarSimpleList B_point PredParen         
    {PredExists($2,$4)}
    ;

ExprLevel0 :
| Projection           {$1}
| BoolEvaluation       {$1}
| ExprLevel2 	       {$1}
    ;

Projection : 
| ProjectionOne    {$1}
| ProjectionTwo    {$1}
    ;
  
/*MG
ProjectionOne : 
    B_prjone B_PARENOPEN ExprLevel0 B_comma ExprLevel0 B_PARENCLOSE 
    {ExprBin(Prj1,$3,$5)}
    ;
*/
ProjectionOne : 
    B_prjone B_PARENOPEN ExprLevel0 B_PARENCLOSE B_PARENOPEN ExprLevel0 B_PARENCLOSE 
    {ExprBin(Prj1,$3,$6)}
    ;

ProjectionTwo : 
    B_prjtwo B_PARENOPEN ExprLevel0 B_PARENCLOSE B_PARENOPEN ExprLevel0 B_PARENCLOSE 
    {ExprBin(Prj2,$3,$6)}
    ;

BoolEvaluation : 
    B_bool PredParen       
    {ExprBool($2)}
    ;
  
ExprLevel2 : 
| Relation                  {$1}
| CartesianProd             {$1}
| PartialFunc               {$1}
| TotalFunc                 {$1}
| PartialInject             {$1}
| TotalInject               {$1}
| PartialSurject            {$1}
| TotalSurject              {$1}
| Bijection                 {$1}
| PartialBij                {$1}
| ExprLevel3                {$1}
    ;
  
PartialFunc : 
    ExprLevel0 B_partialfunc ExprLevel0
    {ExprBin(PartialFunc,$1,$3)} 
    ;
       
Relation : 
    ExprLevel0 B_relation ExprLevel0
    {RelSet($1,$3)}
    ;

CartesianProd :
    ExprLevel0 B_cartesianprod ExprLevel0
    {ExprBin(CartesianProd,$1,$3)}
    ;

TotalFunc : 
    ExprLevel0 B_totalfunc ExprLevel0
    {ExprBin(TotalFunc,$1,$3)} 
    ;

PartialInject : 
    ExprLevel0 B_partialinject ExprLevel0
    {ExprBin(PartialInj,$1,$3)} 
    ;

TotalInject : 
    ExprLevel0 B_totalinject ExprLevel0
    {ExprBin(TotalInj,$1,$3)} 
    ;

PartialSurject : 
    ExprLevel0 B_partialsurject ExprLevel0
    {ExprBin(PartialSurj,$1,$3)} 
    ;

TotalSurject : 
    ExprLevel0 B_totalsurject ExprLevel0
    {ExprBin(TotalSurj,$1,$3)} 
    ;

Bijection : 
    ExprLevel0 B_bijection ExprLevel0           
    {ExprBin(TotalBij,$1,$3)} 
    ;

PartialBij : 
    ExprLevel0 B_partialbij ExprLevel0           
    {ExprBin(PartialBij,$1,$3)} 
    ;

ExprParen : 
    B_PARENOPEN ExprLevel0 B_PARENCLOSE        
    {ExprParen($2)}
    ;

PredParen : 
    B_PARENOPEN Pred B_PARENCLOSE        
    {$2}
    ;


ExprLevel3 : 
       MapletOrPair              {$1}
     | DomainRestrict            {$1}
     | RangeRestrict             {$1}
     | DomainSubstract           {$1}
     | RangeSubstract            {$1}
     | OverRideForward           {$1}
     | OverRideBackward          {$1}
     | RelProd                   {$1}
     | RelProdParallel           {$1}
     | SeqPrepend                {$1}
     | SeqAppend                 {$1}
     | SeqPrefix                 {$1}
     | SeqSuffix                 {$1}
     | SeqConcat                 {$1}
/*MG
     | Structure                 {ExprRecords($1)}
*/
     | RelSeqComp                {$1}
	 ;

RelSeqComp : 
/* (r1 ; r2) */ 
	 B_PARENOPEN  ExprLevel0 B_semicolon ExprLevel0 B_PARENCLOSE
	 {RelSeqComp($2,$4)}
/*i r1 ; r2 
     | 	  ExprLevel3 B_semicolon ExprLevel0 
	 {RelSeqComp($1,$3)}
i*/
         ;

MapletOrPair : 
/* (a|->b) pas nécessaire ...? MG */
/* a|->b */
| ExprLevel3 B_mapletorpair ExprLevel3 
    {ExprNuplet($1::[$3])}
/* (a,b,...) */
| ExprListParen
    {ExprNuplet($1)}
    ;
         
    
DomainRestrict : 
    ExprLevel3 B_domainrestrict ExprLevel0      
    {ExprBin(DomRestrict,$1,$3)}
    ;

RangeRestrict : 
    ExprLevel3 B_rangerestrict ExprLevel0        
    {ExprBin(RanRestrict,$1,$3)}
    ;
  
DomainSubstract : 
    ExprLevel3 B_domainsubstract ExprLevel0            
    {ExprBin(DomSubstract,$1,$3)}
    ;

RangeSubstract : 
    ExprLevel3 B_rangesubstract ExprLevel0      
    {ExprBin(RanSubstract,$1,$3)}
    ;

OverRideForward : 
    ExprLevel3 B_overrideforward ExprLevel0            
    {ExprBin(OverRideFwd,$1,$3)}  
    ;

OverRideBackward : 
    ExprLevel3 B_overridebackward ExprLevel0          
    {ExprBin(OverRideBck,$1,$3)} 
    ;

RelProd : 
    ExprLevel3 B_relprod ExprLevel0            
    {ExprBin(RelProd,$1,$3)}
    ;
  
/* (r1 || r2) MRB 5.11 Expressions de relations */
RelProdParallel : 
    B_PARENOPEN ExprLevel0 B_parallelcomp ExprLevel0 B_PARENCLOSE
    {ExprBin(ParallelComp,$2,$4)}
    ;

/*
\parsersubsec{Expressions sur les  séquences}
*/

SeqPrepend : 
    ExprLevel3 B_preppendseq ExprLevel0                     
    {ExprBin(PrependSeq,$1,$3)}
    ;
  
SeqAppend : 
    ExprLevel3 B_appendseq ExprLevel0        
    {ExprBin(AppendSeq,$1,$3)}
    ;

SeqPrefix : 
    ExprLevel3 B_prefixseq ExprLevel0      
    {ExprBin(PrefixSeq,$1,$3)}
    ;

SeqSuffix : 
    ExprLevel3 B_suffixseq ExprLevel0        
    {ExprBin(SuffixSeq,$1,$3)}
    ;

SeqConcat : 
    ExprLevel3 B_concatseq ExprLevel0        
    {ExprBin(ConcatSeq,$1,$3)}
    ;

/*
\parsersubsec{Expressions arithmétiques}
*/

ExprLevel3 : 
| AdditionNats           {$1}
| DiffNats               {$1}
| NatSetRange            {$1}
    ;

AdditionNats : 
    ExprLevel3 B_plus ExprLevel0                  
    {ExprBin(Plus,$1,$3)}
    ;

DiffNats : 
    ExprLevel3 B_minus ExprLevel0         
    {ExprBin(Minus,$1,$3)}
/*i MG ???
| ExprParen B_minus ExprLevel0              
    {ExprBin(Minus,$1,$3)}
i*/
    ;

NatSetRange : 
    ExprLevel3 B_natsetrange ExprLevel0
    {ExprBin(NatSetRange,$1,$3)}
    ;
  
ExprLevel3 : 
| ProdSetaOrNats            {$1}
| Puissance                 {$1}
| DivisionNats              {$1}
| RemainderNats             {$1}
| Successor                 {$1}
| Predecessor               {$1}
    ;

Puissance : 
    ExprLevel3 B_power ExprLevel0
    {ExprBin(Puissance,$1,$3)}
    ;

ProdSetaOrNats : 
    ExprLevel3 B_mul ExprLevel0
    {ExprBin(Mul,$1,$3)}
    ;
       
DivisionNats : 
    ExprLevel3 B_div ExprLevel0         
    {ExprBin(Div,$1,$3)}
    ;

RemainderNats : 
    ExprLevel3 B_mod ExprLevel0
    {ExprBin(Mod,$1,$3)}
    ;
       
Predecessor : 
    B_pred ExprParen  
    {ExprUn(Pred,$2)}
    ; 
       
Successor : 
    B_succ ExprParen
    {ExprUn(Succ,$2)}
    ; 

ExprLevel3 :
    UnionSets	   {$1}
| IntersectionSets {$1}
| DiffSets {$1}
    ;


UnionSets : 
    ExprLevel3 B_unionsets ExprLevel0           
    {ExprBin(UnionSets,$1,$3)}
    ;
  
IntersectionSets : 
    ExprLevel3 B_intersectionsets ExprLevel0  
    {ExprBin(InterSets,$1,$3)}
    ;

DiffSets : 
    ExprLevel3 B_setminus ExprLevel0           
    {ExprBin(SetMinus,$1,$3)}
    ;
  
ExprLevel3 :  
    RelImage      
    {$1}
| FunctionInverse           
    {$1}
| FunctionApplic            
    {$1} 
    ;

FunctionApplic : 
    ExprLevel3 ExprListParen    
    {ExprFunCall($1,$2)}
    ;

RelImage : /* repris de IRIT */
    ExprLevel3 SequenceEnum
    { match $2 with
      [x] -> ExprBin(Image,$1,x)
    | _ -> parse_error "RelImage"
    }
    ;

FunctionInverse : 
    ExprLevel3 B_tilde         
    {ExprUn(Tilde,$1)}
    ;
       
ExprLevel3 : 
| SequenceEnum	        {ExprSeq(SeqEnum($1))}
| SetComprEnum	        {ExprSet($1)}
| Naturals	        {ExprSet(SetPredefined($1))}
| Var		        {$1}
| SetEmpty	        {ExprSet($1)}
| Number	        {ExprNumber($1)}	
| BoolConstant	        {ExprBoolConstant($1)}	
| String	        {$1}
| SeqExpr	        {$1}
| UnionQ                {$1}
| InterQ                {$1}
| GeneralSum            {$1}
| GeneralProd           {$1}
| Lambda	        {$1}
/*MG
| RecordsExtension	{ExprRecords($1)}
*/
| ExprParen             {$1}
| FunName1 ExprLevel3   {ExprUn($1,$2)}   /*MG shift/reduce!! */
| FunName2Unaire B_PARENOPEN ExprLevel0 B_PARENCLOSE 
    {ExprUn($1,$3)}     /* op(x) */
| FunName2Binaire B_PARENOPEN ExprLevel0 B_comma ExprLevel0 B_PARENCLOSE
    {ExprBin($1,$3,$5)} /* op(x,y) */
    ;
       

SeqExpr :
| SeqEmpty              {ExprSeq($1)}
    ;

FunName1 : 
| B_minus           {UMinus}
| B_closure         {Closure}
| B_closureone      {ClosureOne}
| B_cod             {Cod}
| B_perm            {Perm}
| B_conc            {Conc}              /* MRB 5.19 */

    ;

FunName2Unaire :
| B_min     {Min}
| B_max     {Max}
| B_card    {Card}
| B_POW     {Pow}
| B_POWONE  {PowOne}
| B_FIN     {Fin}
| B_FINONE  {FinOne}
| B_id      {Identity}
| B_dom     {Dom}
| B_ran     {Ran}
/* MG ? */



| B_seq     {Seq}
| B_seqone  {SeqOne}
| B_iseq    {ISeq}
| B_iseqone {ISeqOne}


/* MRB 5.16 Expressions de fonctions */       
| B_fnc     {RelFnc}
| B_rel     {FncRel}

/* MRB 5.18 Expressions de suites */
| B_size    {Size}
| B_first   {First}
| B_last    {Last}
| B_front   {Front}
| B_tail    {Tail}
| B_rev     {Rev}


/* MRB 5.8 Expressions ensemblistes */
| B_union   {UnionGen}
| B_inter   {InterGen}


/* MRB 5.20 Ensembles d'arbres */
| B_tree    {Tree}
| B_btree   {Btree}

/* MRB 5.21 Expressions d'arbres */
| B_top     {Top}
| B_sons    {Sons}
| B_prefix  {Prefix}
| B_postfix {Postfix}
| B_sizet   {SizeT}
| B_mirror   {Mirror}

/* MRB 5.23 Expressions d'arbres binaires */
| B_left    {Left}
| B_right   {Right}
| B_infix   {Infix}

    ;

FunName2Binaire :
| B_power       {Puissance}
| B_plus        {Plus}
| B_mul         {Mul}
| B_div         {Div}
| B_mod         {Mod}
| B_natsetrange {NatSetRange}     

/*MG a replacer */
| B_prjone      {Prj1}
| B_prjtwo      {Prj2}
/*  */

/* MRB 5.22 Expressions de noeuds d'arbres */
| B_rank        {Rank}
| B_father      {Father}
| B_subtree     {SubTree}
| B_arity       {Arity}


    ;

/* (e1, ..., en) */
ExprListParen :  
    B_PARENOPEN ExprList ParenClose     
    {$2}
    ;


/* MRB 5.8 Expressions ensemblistes */

PointPart :
    B_point B_PARENOPEN Pred B_such ExprLevel0 B_PARENCLOSE 
    {($3,$5)}
    ;

UnionQ : 
| B_UNION BrackVarSimpleList PointPart
    {let (p,e) = $3 in ExprSet(SetUnionQ($2, p, e))}
| B_UNION Identifier PointPart
    {let (p,e) = $3 in ExprSet(SetUnionQ([$2], p, e))}
    ;

/* MRB 5.8 Expressions ensemblistes */
InterQ :
| B_INTER BrackVarSimpleList PointPart
    {let (p,e) = $3 in ExprSet(SetInterQ($2, p, e))}
| B_INTER Identifier PointPart
    {let (p,e) = $3 in ExprSet(SetInterQ([$2], p, e))}
    ;

GeneralSum : 
    B_SIGMA BrackVarSimpleList PointPart 
    {let (p,e) = $3 in ExprSIGMA($2,p,e)}
| B_SIGMA VarSimple PointPart
    {let (p,e) = $3 in ExprSIGMA([$2],p,e)}
    ;

GeneralProd : 
    B_PI BrackVarSimpleList PointPart 
    {let (p,e) = $3 in ExprPI($2,p,e)}
    ;

SequenceEnum : 
    B_BRACKOPEN ExprList B_BRACKCLOSE        
    {$2}
    ;
  
SetComprEnum : 
    B_CURLYOPEN SetComprBody B_CURLYCLOSE            
    {$2}
    ;

Lambda : 
| B_lambda VarSimpleList PointPart
    {let (p,e) = $3 in ExprLambda($2,p,e)}

| B_lambda BrackVarSimpleList PointPart 
    {let (p,e) = $3 in ExprLambda($2,p,e)}
    ;

Naturals : 
| B_NAT          {NAT}
| B_NATONE       {NAT1}
| B_INT          {INT}
| B_NATURAL      {NATURAL}
| B_NATURALONE   {NATURAL1}
| B_INTEGER      {INTEGER}
| B_BOOL         {BOOL}
    ;

SetEmpty : 
    B_emptyset           
    {SetEmpty}
    ;
  
SeqEmpty : 
    B_seqempty           
    {SeqEmpty}
    ;


ExprList : 
    ExprList B_comma ExprLevel0
    {$1@[$3]}
| ExprLevel0
    {[$1]}  
    ;

SetComprBody : 
	 ExprList B_such Pred
         {SetComprPred(List.map expr2id $1,$3)}
     | ExprList         
         {SetCompr($1)}
         ;
       
BrackVarSimpleList : 
	 B_PARENOPEN VarSimpleList B_PARENCLOSE             
         {$2}
/*i
MG 
     | VarSimpleList
         {$1} 
i*/
	 ;

Number : 
	 B_NUMBER      
	 {Number(Int32.of_string($1))}
     | B_MAXINT        
	 {MaxNumber}
     | B_MININT        
	 {MinNumber}
         ;

BoolConstant :
         B_true 
         {TrueConstant}
     |   B_false
	 {FalseConstant}
	 ;
String : 
	 B_STRING                
	 {ExprString($1)}
	 ;

/*
\parsersubsec{Records}
*/
/* Structure MRB 5.9 Expressions de records 
Structure : 
	 B_struct B_PARENOPEN RecordsItemList B_PARENCLOSE    
         {RecordsWithField($3)}
	 ; 


RecordsItemList : 
	 RecordsItemList B_comma RecordsItem
         {$1@[$3]}
     | RecordsItem   
         {[$1]}
         ;

RecordsItem : 
	 Identifier B_in ExprLevel0
	 {($1, $3)}
         ;

RecordsExtension : 
	 B_rec B_PARENOPEN RecordsItemList B_PARENCLOSE
         {RecordsWithField($3)}
     | B_rec B_PARENOPEN RecordsValueList B_PARENCLOSE
         {Records($3)}
         ; 

RecordsValueList : 
	 RecordsValueList B_comma ExprLevel0
         {$1@[$3]}
     | ExprLevel0    
         {[$1]}
         ;
       */
/* MRB Champ de record */

/*SC : je ne sais pas trop ce qu'on parse, ici... 
RecordField : 
     | Identifier  B_quote Identifier   
         {RecordsAccess(ExprId($1), $3)}
     | ExprParen B_quote Identifier   
         {RecordsAccess($1, $3)}
         ;

*/
/* Error processing (very primitive...) */

End : 
	 B_END {$1}
     |  {parse_error  "END expected"} 
	 ;

Begin : 
	 B_BEGIN 
	 {$1}
     | {parse_error "BEGIN expected" }
	 ;

Then : 
	 B_THEN 
	 {$1}
	 ;

ParenClose : 
	 B_PARENCLOSE 
	 {$1}
	 ;

Btype : ExprLevel2  {$1}
	 ;

%%
