/**********************************************************************
 * rv
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
 *
 * Revision 1.11  2003/10/02 22:57:02  david
 * Added a BDD reordering heuristics to try to improve the generation of
 * proof obligations (so far, the results are not up to our expectations).
 *
 * Added two new values to the verbose option to make it easier to benchmark
 * and certificate the tool.
 *
 * Revision 1.10  2003/05/23 19:22:04  deharbe
 * Important modifications in the architecture of rv.
 *
 * Changed the set of program options.
 *
 * SPASS/flotter now handles quantifiers.
 *
 * Revision 1.9  2003/04/09 09:32:43  deharbe
 * Changed syntax of RV theory, so that variables must be explicitly
 * quantified.
 *
 * Set FLOTTER as the default clausification method for the theory.
 *
 * Revision 1.8  2003/04/07 09:50:54  deharbe
 * Added support for integers in front-end.
 *
 * Revision 1.7  2003/02/11 10:04:30  deharbe
 * Set the correct version number.
 *
 * Revision 1.6  2003/02/11 09:57:17  deharbe
 * Release 0.2.1
 *
 * Revision 1.5  2003/02/10 16:31:11  deharbe
 * Fixed the following bugs:
 *   - made formula preprocessing work with subsumed paths elimination.
 *   - propositions appearing in axioms mixed with other kinds of literals
 *   are no longer abstracted away.
 *   - only hypothesis literals are used to construct the BDD that simplifies
 *   the goal in the subsumed paths elimination.
 *
 * Moved the PCL related code to a different location (a specific library).
 *
 * Adopted generally more efficient default settings.
 *
 * Revision 1.4  2003/01/30 08:56:09  deharbe
 * Subsumed path elimination refactored to make it more easily testable.
 *
 * Default values of options have a more efficient setting.
 *
 * Revision 1.3  2003/01/21 10:34:56  deharbe
 * Incremental verification: fffffffffaster!
 *
 * Revision 1.2  2003/01/16 13:41:14  deharbe
 * Detect BDD overflow (and quit if that happens).
 * Simplifies goal with ground axioms.
 *
 * Revision 1.1.1.1  2002/12/17 16:27:19  deharbe
 * initial import into CVS
 *
 *
 * Copyright 2002, 2003 LORIA and UFRN
 *
 **********************************************************************/
/* {{{ Include directives */
#include <sys/resource.h>
#include <string.h>
#include <argp.h>
#include <stdlib.h>
#include "rv_opt.h"
/* }}} */
/* {{{ Declaration of local functions */
static error_t parse_opt (int key, char * arg, struct argp_state * state);
/* }}} */
/* {{{ Declaration of local variables */
static char doc[] = "rv -- the two face(s) of validity checking";
static char args_doc[] = "FILENAME";
static const char * argp_program_version = "haRVey 0.3.1rc1";
static const char * argp_program_bug_address = "<david@dimap.ufrn.br>";
static struct argp_option options[] = 
  {
    {"auto", 'a', 0, 0, "Gives E-prover full control of ordering constraints and strategy (set by default)"},
    {"case-split", 'c', 0, 0, "Unsets subsumed path elimination heuristics"},
    {"delete-files", 'D', 0, 0, "Deletes trace files on-the-fly"},
    {"e-options", 'e', "STRING", 0, "Options sent to the E prover"},
    {"output-directory", 'o', "DIRECTORY", 0, "Specifies directory where trace files storing proof obligations and results are stored (default is /tmp)"},
    {"path-elimination", 'p', 0, 0, "Enables subsumed path elimination heuristics (overrides --case-split), set by default"},
    {"reorder-heuristic", 'r', 0, 0, "Enables BDD reordering heuristics"},
    {"safe", 'S', 0, 0, "Plays it safe w.r.t. term ordering strategies in the saturation phase (cancels option --auto)"},
    {"verbose", 'v', "integer", 0, "0 is silent, 1 shows the main steps, 2 prints debugging data, 3 overflows the terminal, -1 and -2 can be used to tabulate performances"},
    {"all-counterexamples", 'x', 0, 0, "Prints all counterexamples (default is one counterexample)"},
    {0}
  };
/* }}} */
/* {{{ Declaration of global variables */
RVOptions OPTIONS;
struct argp argp = {options, parse_opt, args_doc, doc, 0, 0, 0};
/* }}} */
/* {{{ Definition of local functions */
/* {{{ static error_t parse_opt (int key, char * arg, struct argp_state * state) */
static error_t parse_opt (int key, char * arg, struct argp_state * state)
{
  RVOptions * myOptions = (RVOptions *) state->input;
/*  struct rlimit limit = {RLIM_INFINITY, RLIM_INFINITY}; */

  switch (key)
    {
    case 'a':
      myOptions->Safe = 0;
      break;
    case 'D':
      myOptions->DeleteFiles = 1;
      break;
    case 'c':
      myOptions->SubsumedPathsElimination= 0;
      break;
    case 'e':
      myOptions->EOptions = strdup(arg);
      break;
    case 'o':
      myOptions->OutputDirectory = arg;
      break;
    case 'p':
      myOptions->SubsumedPathsElimination = 1;
      break;
    case 'r':
      myOptions->ReorderingHeuristics = 1;
      break;
    case 'S':
      myOptions->Safe = 1;
      break;
    case 'v':
      sscanf(arg, "%i", &myOptions->Verbose);
      break;
    case 'x':
      myOptions->AllCounterExamples = 1;
      break;
    case ARGP_KEY_ARG:
      if (state->arg_num >= 1)
	argp_usage(state);
      myOptions->Filename = arg;
      break;
    case ARGP_KEY_END:
      if (state->arg_num < 1)
	{
	  argp_usage(state);
	}
      break;
    default:
      return ARGP_ERR_UNKNOWN;
    }
  return 0;
}
/* }}} */
/* }}} */
/* {{{ Definition of global functions */
/* {{{  void OPTinit(void) */
void OPTinit(void)
{
  OPTIONS.Safe = 0;
  OPTIONS.DeleteFiles = 0;
  OPTIONS.OutputDirectory = "/tmp";
  OPTIONS.ShowStatistics = 0;
  OPTIONS.Verbose = 1;
  OPTIONS.AllCounterExamples = 0;
  OPTIONS.SubsumedPathsElimination = 1;
  OPTIONS.ReorderingHeuristics = 0;
  OPTIONS.Filename = 0;
  OPTIONS.EOptions = 0;
}
/* }}} */
/* {{{  void OPTprint(int argc, char * argv[], FILE * outFile) */
void OPTprint(int argc, char * argv[], FILE * outFile)
{
  int i;

  for (i = 0; i < argc; i += 1)
  {
    fprintf(stdout, "%s ", argv[i]);
  }
  fprintf(stdout, "\n");
  fprintf(outFile, "           input file: %s,\n", OPTIONS.Filename);
  fprintf(outFile, "     path elimination: %s.\n", OPTIONS.SubsumedPathsElimination == 0 ? "off" : "on");
  fprintf(outFile, "reordering heuristics: %s.\n", OPTIONS.ReorderingHeuristics == 0 ? "off" : "on");
  fprintf(outFile, "             ordering: %s,\n", OPTIONS.Safe == 0 ? "auto" : "safe");
  fprintf(outFile, "     output directory: %s,\n", OPTIONS.OutputDirectory);
  fprintf(outFile, "        verbose level: %i,\n", OPTIONS.Verbose);
  fprintf(outFile, "      counterexamples: %s,\n", OPTIONS.AllCounterExamples == 0 ? "all" : "first");
}
/* }}} */
/* }}} */
