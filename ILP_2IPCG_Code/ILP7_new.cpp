/*
@ Azam
Applying ILP sufficient
*/
#include <set>
#include <iostream>
#include <cstdlib>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <deque>
#include <strstream>
#include <exception>
#include <memory>
#include <ilcplex/ilocplex.h>

ILOSTLBEGIN


#include "graph.h"
#include "debug.h"
#include "cross_timer.h"

typedef IloArray<IloNumVarArray> IloNumVarArray2;

typedef unordered_map<edge, IloNumVar> edgeVarMap;
typedef edgeVarMap::value_type eVarMapValT;

typedef unordered_map<edge, bool> edgeBoolMap;
typedef edgeBoolMap::value_type eBoolMapValT;

template <template<class...> class container>
void buildPCG_ILP7(IloModel& mod,
	const Graph<container>& G, // graph to be tested
	const Graph<container>& T, // candidate witness tree
	const IloInt& alpha,       // a positive integer parameter
	const IloNum& beta,       // a p
	edgeVarMap& varSigma,
	edgeVarMap& varLambda,
	edgeVarMap& varW,
	IloNumVar& varD1min,       // First interval minimum bound
	IloNumVar& varD1max,       // First interval maximum bound
	IloNumVar& varD2min,       // Second interval minimum bound
	IloNumVar& varD2max,
	edgeVarMap& varB21,
	edgeVarMap& varB22,
	edgeVarMap& varB23,
	edgeVarMap& varB31,
	edgeVarMap& varB32,
	edgeVarMap& varB33,
	edgeVarMap& varB41,
	edgeVarMap& varB42,
	edgeVarMap& varB43) {

	// Initialize the environment
	MSG("43");
	IloEnv env = mod.getEnv();

	// Clear mappings for edge variables
	varSigma.clear();
	varLambda.clear();
	varW.clear();

	// Define and initialize the interval variables
	varD1min = IloNumVar(env, 1, alpha, ILOFLOAT, "d1_min"); // First interval minimum
	varD1max = IloNumVar(env, 1, alpha, ILOFLOAT, "d1_max"); // First interval maximum
	varD2min = IloNumVar(env, 1, alpha, ILOFLOAT, "d2_min"); // Second interval minimum
	varD2max = IloNumVar(env, 1, alpha, ILOFLOAT, "d2_max"); // Second interval maximum

	//For leaves
	MSG("55");
	vertex q = 0;
	for (const auto& vv : T.vertices) {
		q = std::max(q, vv);
		// q = max(q, vv);
	}
	++q;

	container <vertex> tLeaves;
	T.get_leaves(tLeaves);
	DBG1D(tLeaves);

	// next initialize var sigma_{u, s}, u \in V(G), s \in L(T) \cup {q}
	for (const auto& u : G.vertices) {
		edge ee(u, q);
		stringstream ts;
		ts << "sigma(" << u << "," << q << ")";
		string tss;
		ts >> tss;
		IloBoolVar tsigma(env, tss.c_str());
		varSigma[ee] = tsigma;
		//tsigma.end(); // will this destroy the copy in the map? - yes
		for (const auto& s : tLeaves) {
			edge es(u, s);
			stringstream tts;
			tts << "sigma(" << u << "," << s << ")";
			string ttss;
			tts >> ttss;
			IloBoolVar ttsigma(env, ttss.c_str());
			varSigma[es] = ttsigma;
			// ttsigma.end(); // is this necessary, even safe? - Don't do it!
		}
	}

	//initilize lambda and binary variables
	for (const auto& u : G.vertices) {
		for (const auto& v : G.vertices) {
			if (u >= v) continue;
			edge euv(u,v);
			DBG1(euv);

			if (isIn(euv, G.edges)) {
				cout << "In G" << endl;
				stringstream nss;
				nss << "Elambda" << euv;
				string lname;
				nss >> lname;
				IloBoolVar lVar(env, lname.c_str());
				varLambda[euv] = lVar;
			}
			else  // if not an edge
			{
				cout << "N in G" << endl;
				stringstream nss;
				nss << "NElambda" << euv;
				string lname;
				nss >> lname;
				IloIntVar lVar(env, 2, 4, lname.c_str());
				varLambda[euv] = lVar;

                //FOR B[i][j], i=2, j=1,2,3
				// Initialize B21 (IloBoolVar, boolean variable)
				stringstream b21_ss;
				b21_ss << "B21_" << u << "_" << v;
				string b21_name;
				b21_ss >> b21_name;
				IloBoolVar b21Var(env, b21_name.c_str());
				varB21[euv] = b21Var;
				// Initialize B22 (IloBoolVar, boolean variable)
				stringstream b22_ss;
				b22_ss << "B22_" << u << "_" << v;
				string b22_name;
				b22_ss >> b22_name;
				IloBoolVar b22Var(env, b22_name.c_str());
				varB22[euv] = b22Var;
				// Initialize B23 (IloBoolVar, boolean variable)
				stringstream b23_ss;
				b23_ss << "B23_" << u << "_" << v;
				string b23_name;
				b23_ss >> b23_name;
				IloBoolVar b23Var(env, b23_name.c_str());
				varB23[euv] = b23Var;

					//FOR B[i][j], i=3, j=1,2,3
			   // Initialize B31 (IloBoolVar, boolean variable)
				stringstream b31_ss;
				b31_ss << "B31_" << u << "_" << v;
				string b31_name;
				b31_ss >> b31_name;
				IloBoolVar b31Var(env, b31_name.c_str());
				varB31[euv] = b31Var;
				// Initialize B32 (IloBoolVar, boolean variable)
				stringstream b32_ss;
				b32_ss << "B32_" << u << "_" << v;
				string b32_name;
				b32_ss >> b32_name;
				IloBoolVar b32Var(env, b32_name.c_str());
				varB32[euv] = b32Var;
				// Initialize B33 (IloBoolVar, boolean variable)
				stringstream b33_ss;
				b33_ss << "B33_" << u << "_" << v;
				string b33_name;
				b33_ss >> b33_name;
				IloBoolVar b33Var(env, b33_name.c_str());
				varB33[euv] = b33Var;

				//FOR B[i][j], i=4, j=1,2,3
			   // Initialize B41 (IloBoolVar, boolean variable)
				stringstream b41_ss;
				b41_ss << "B41_" << u << "_" << v;
				string b41_name;
				b41_ss >> b41_name;
				IloBoolVar b41Var(env, b41_name.c_str());
				varB41[euv] = b41Var;
				// Initialize B42 (IloBoolVar, boolean variable)
				stringstream b42_ss;
				b42_ss << "B42_" << u << "_" << v;
				string b42_name;
				b42_ss >> b42_name;
				IloBoolVar b42Var(env, b42_name.c_str());
				varB42[euv] = b42Var;
				// Initialize B43 (IloBoolVar, boolean variable)
				stringstream b43_ss;
				b43_ss << "B43_" << u << "_" << v;
				string b43_name;
				b43_ss >> b43_name;
				IloBoolVar b43Var(env, b43_name.c_str());
				varB43[euv] = b43Var;

			}
		}
	}
	cout << "Lambda generated" << endl;

	
	// Finally, w_e vars, for e in T.edges
	for (const auto& ee : T.edges) {
		if (ee.first >= ee.second) continue;
		// else:
		stringstream wss;
		wss << "w" << ee;
		string wname;
		wss >> wname;
		IloNumVar we(env, 0, alpha, ILOFLOAT, wname.c_str());
		// handle the upper bound on w_e in declaration
		varW[ee] = we;
		// we.end(); // ending the we variable
	}
	DBG1D(varW);

	MSG("Initialized all variables");

	// Done with initializing the variables
	//mod.add(varD1min >= 1);
	mod.add(varD1min <= varD1max);
	mod.add(varD1max+ beta <= varD2min);
	mod.add(varD2min <= varD2max);
	//mod.add(varD2max <= alpha);
	

// Now, prepare a map for E_T (u, v), for all u, v ∈ L(T)
	unordered_map < edge, container<edge> > etEdgeMap;
	typedef typename unordered_map < edge, container<edge> >::value_type etMapValT;
	unordered_map < edge, IloExpr > wstMap;
	typedef typename unordered_map < edge, IloExpr >::value_type wstMapPair;


	for (const auto& u : tLeaves) {
		for (const auto& v : tLeaves) {
			if (u >= v) continue;  // only add pairs for u < v

			container<edge> thePath;
			T.getPathEdges(u, v, thePath); // beware, thePath contains directed edges

			DBG1D(thePath);  // Existing debug function (keep it if useful)

			IloExpr etVarSum(env);
			for (const auto& ee : thePath) {
				edge eu = ee.undirect();
				etVarSum += varW[eu];
			}

			edge e1(u, v);
			edge e2(v, u);
			wstMap[e1] = etVarSum;
			wstMap[e2] = etVarSum;
			// etVarSum.end();  // is it safe to end this here?
		}
	}

	MSG("Precomputed the expressions for w_{st}, s, t, in L(T)");

	IloInt n = G.getN();
	for (const auto& u : G.vertices) {
		for (const auto& v : G.vertices) {
			if (u >= v) continue;
			// else:
			edge euv(u, v);
			DBG1(euv);
			for (const auto& s : tLeaves) {
				for (const auto& t : tLeaves) {
					if (s == t) continue; //
					// else:
					edge est(s, t);
					edge us(u, s);
					edge vt(v, t);
					DBG1(est);
					IloExpr penalty(env);
					penalty = n * alpha * (2 - varSigma[us] - varSigma[vt]);
					DBG1(penalty);

						if (isIn(euv, G.edges)) {
							MSG("euv in E(G)");
							
							// Interval 1: Lower Bound

							stringstream uvstStreamLB1;
							uvstStreamLB1 << "Edge_LB1_" << euv << "_" << est;
							string uvstNameLB1 = uvstStreamLB1.str();
							DBG1(uvstNameLB1);

							IloExpr exprLB1(env);
							exprLB1 = wstMap[est] + penalty + (varLambda[euv]) * n * alpha - varD1min;
							DBG1(exprLB1);
							IloRange uvstLB1(env, 0, exprLB1, IloInfinity, uvstNameLB1.c_str());
							mod.add(uvstLB1);
							exprLB1.end();

							// Interval 1: Upper Bound
							stringstream uvstStreamUB1;
							uvstStreamUB1 << "Edge_UB1_" << euv << "_" << est;
							string uvstNameUB1 = uvstStreamUB1.str();
							DBG1(uvstNameUB1);

							IloExpr exprUB1(env);
							exprUB1 = wstMap[est] - penalty - (varLambda[euv]) * n * alpha  - varD1max;
							DBG1(exprUB1);
							IloRange uvstUB1(env, -IloInfinity, exprUB1, 0, uvstNameUB1.c_str());
							mod.add(uvstUB1);
							exprUB1.end();


							// Interval 2: Lower Bound
							stringstream uvstStreamLB2;
							uvstStreamLB2 << "Edge_LB2_" << euv << "_" << est;
							string uvstNameLB2 = uvstStreamLB2.str();
							DBG1(uvstNameLB2);

							IloExpr exprLB2(env);
							exprLB2 = wstMap[est] + penalty + (1 - varLambda[euv]) *n * alpha - varD2min;
							DBG1(exprLB2);
							IloRange uvstLB2(env, 0, exprLB2, IloInfinity, uvstNameLB2.c_str());
							mod.add(uvstLB2);
							exprLB2.end();

							// Interval 2: Upper Bound
							stringstream uvstStreamUB2;
							uvstStreamUB2 << "Edge_UB2_" << euv << "_" << est;
							string uvstNameUB2 = uvstStreamUB2.str();
							DBG1(uvstNameUB2);

							IloExpr exprUB2(env);
							exprUB2 = wstMap[est] - penalty - (1 - varLambda[euv]) * n * alpha - varD2max;
							DBG1(exprUB2);
							IloRange uvstUB2(env, -IloInfinity, exprUB2, 0, uvstNameUB2.c_str());
							mod.add(uvstUB2);
							exprUB2.end();
							//Free memory
							
						}


					else { // edge uv \in eBar(G)
						MSG("euv in eBar(G)");

						//For interval [1, dmin1)
						mod.add(2*varB21[euv] + 3*varB22[euv] + 4*varB23[euv] == varLambda[euv]);
						mod.add(varB21[euv] + varB22[euv] + varB23[euv] == 1);

						stringstream uvstStreamUB;
						uvstStreamUB << "Nonedge_UB" << euv << est;
						string uvstUBName;
						uvstStreamUB >> uvstUBName;
						IloExpr exprUB(env);
						exprUB = wstMap[est] - penalty - (3*varB22[euv] + 4*varB23[euv])*n* alpha - varD1min;


						IloRange uvstUB(env, -IloInfinity, exprUB, -1, uvstUBName.c_str());
						DBG1(uvstUB);
						mod.add(uvstUB);
						exprUB.end();
						// uvstUB.end(); // is it safe to end this contraint?
						
						//for interval(dmax1, dmin2)
						mod.add(2*varB31[euv] + 3*varB32[euv] + 4*varB33[euv] == varLambda[euv]);
						mod.add(varB31[euv] + varB32[euv] + varB33[euv] == 1);

						stringstream uvstStreamLB1;
						uvstStreamLB1 << "Nonedge_LB1" << euv << est;
						string uvstLB1Name;
						uvstStreamLB1 >> uvstLB1Name;
						IloExpr exprLB1(env);
						exprLB1 = wstMap[est] + penalty + (2*varB31[euv]+ 4*varB33[euv]) * n * alpha - varD1max;
						IloRange uvstLB1(env, 1, exprLB1, IloInfinity, uvstLB1Name.c_str());
						DBG1(uvstLB1);
						mod.add(uvstLB1);
						exprLB1.end();
						// uvstLB.end(); // is it safe to end this contraint?

						stringstream uvstStreamUB1;
						uvstStreamUB1 << "Nonedge_UB1" << euv << est;
						string uvstUB1Name;
						uvstStreamUB1 >> uvstUB1Name;
						IloExpr exprUB1(env);
		
						exprUB1 = wstMap[est] - penalty - (2*varB31[euv] + 4*varB33[euv]) * n * alpha - varD2min;

						IloRange uvstUB1(env, -IloInfinity, exprUB1, -1, uvstUB1Name.c_str());
						DBG1(uvstUB1);
						mod.add(uvstUB1);
						exprUB1.end();
						// uvstUB.end(); // is it safe to end this contraint?

						// For interval (dmin2, alpha]
						mod.add(2*varB41[euv] + 3*varB42[euv] + 4*varB43[euv] == varLambda[euv]);
						mod.add(varB41[euv] + varB42[euv] + varB43[euv] == 1);

						stringstream uvstStreamLB;
						uvstStreamLB << "Nonedge_LB" << euv << est;
						string uvstLBName;
						uvstStreamLB >> uvstLBName;
						IloExpr exprLB(env);
						exprLB = wstMap[est] + penalty + (2*varB41[euv] + 3*varB42[euv]) * n * alpha - varD2max;

						IloRange uvstLB(env, 1, exprLB, IloInfinity, uvstLBName.c_str());
						DBG1(uvstLB);
						mod.add(uvstLB);
						exprLB.end();
						// uvstLB.end(); // is it safe to end this contraint?
						

						// uvstLB.end(); // is it safe to end this contraint?
					}	// if-else euv \in E(G)
				} // for t in L(T)
			} // for s in L(T)
		} // for v in V(G)
	} // for u in V(G)

	MSG("Completed Constraints (3)-(6)");

	for (const auto& v : G.vertices) {
		stringstream streamName;
		streamName << "Sum_edges_vrtx(" << v << ")";
		string nameStr;
		streamName >> nameStr;
		IloExpr sumExpr(env);
		edge vq(v, q);
		sumExpr += varSigma[vq];
		for (const auto& s : tLeaves) {
			edge vs(v, s);
			sumExpr += varSigma[vs];
		}
		IloRange constr(env, 1, sumExpr, 1, nameStr.c_str());
		DBG1(sumExpr);
		DBG1(constr);
		mod.add(constr);
		sumExpr.end();
		// constr.end(); // is it ok to end this constraint here? - No!
	} // for v in V(G)

	MSG("Added edgeSum == 1, forall v in V");

	for (const auto& s : tLeaves) {
		IloExpr sumExpr(env);
		for (const auto& v : G.vertices) {
			edge vs(v, s);
			sumExpr += varSigma[vs];
		}
		DBG1(sumExpr);
		stringstream streamName;
		streamName << "Sum_edges_leaf(" << s << ")";
		string sName;
		streamName >> sName;
		IloRange constr(env, -IloInfinity, sumExpr, 1, sName.c_str());
		DBG1(constr);
		mod.add(constr);
		sumExpr.end();
		// constr.end(); // is it ok to end this constraint here? - No!
	} // for s in L(T)

	MSG("Added edgeSum == 1, forall s in L(T)");


	//Finally, the objective
	IloExpr objExpr(env);
	for (const auto& v : G.vertices) {
		edge vq(v, q);
		objExpr += varSigma[vq];
	}
	IloObjective obj(env, objExpr, IloObjective::Sense::Minimize, "Objective_func");
	mod.add(obj);
	DBG1(obj);
	objExpr.end();
	//obj.end(); // is this safe?
}

int main(int argc, char** argv) {
	//Graph<std::unordered_set> G;
	//Graph<std::unordered_set> T;
	vertexMap sigma;
	edgeBoolMap pi;
	edgeVarMap varSigma, varLambda, varW, varB21, varB22, varB23, varB31, varB32, varB33, var41, varB42, varB43;
	IloNumVar varD1min, varD1max, varD2min, varD2max;
	//IloInt alpha = 300;

	string graphFile, treeFile;
	treeFile = string(argv[1]);
	graphFile = string(argv[2]);
	int Graph_num_ver = atoi(argv[3]);
	int solver_time_limit = atoi(argv[4]);
	IloInt alpha = atoi(argv[5]);
	IloNum beta = atoi(argv[6]);
	DBG1(treeFile);
	DBG1(graphFile);
	//if (argc > 5) alpha = atoi(argv[4]);//can change alpha


	ifstream ifsTreeFile;
	// open filestream
	try {
		ifsTreeFile.open(treeFile);
	}
	catch (const exception& e) {
		cerr << "Couldn't open '" //<< filename
			<< "' for reading!" << endl;
		throw(e);
	}

	if (!ifsTreeFile.is_open()) {
		cerr << "Error, in tree file not initialized!" << endl;
		throw(-1);
	}

	istream* isTreeFile = &ifsTreeFile;

	/*T.read_undirected_noweights(is);
	ifs.close();
	DBG1(T);*/
	//storing trees in a vector instead of reading again and again from the file//
	vector <Graph<unordered_set>> VecTrees;
	Graph<unordered_set> T;
	while (T.read_nauty_g(isTreeFile) == true) {
		VecTrees.push_back(T);
	}
	//Graph<unordered_set> T;
	ifsTreeFile.close();
	DBG1(VecTrees.size());
	//return 0;

	ifstream ifsGraphFile;
	// open filestream
	try {
		ifsGraphFile.open(graphFile);
	}
	catch (const exception& e) {
		cerr << "Couldn't open '" //<< filename
			<< "' for reading!" << endl;
		throw(e);
	}

	if (!ifsGraphFile.is_open()) {
		cerr << "Error, in graph file not initialized!" << endl;
		throw(-1);
	}
	istream* isGraphFile = &ifsGraphFile;
	/*G.read_undirected_noweights(is);
	ifs.close();
	*/
	///Time file
	string stimeFile;
	stimeFile = to_string(Graph_num_ver) + "_timeFile_v1_time" + to_string(solver_time_limit) + "_alpha" + to_string(alpha)
		+ ".txt";

	ofstream ofstimeFile;
	ofstimeFile.open(stimeFile);
	if (!ofstimeFile.is_open()) {
		cerr << "Error: Time  file "
			<< " not initialized!" << endl;
		throw(-1);
	}
	ostream* ostimeFile = &ofstimeFile;


	///
	//output files: Identified PCGs with proof and further investigation//
	string sIPcgIlp7, sNIGraphIlp7;//not identified graphs by Ilp 7
	sIPcgIlp7 = to_string(Graph_num_ver) + "IPcgIlp7_v1_time" + to_string(solver_time_limit) + "_alpha" + to_string(alpha)
		+ ".txt";
	sNIGraphIlp7 = to_string(Graph_num_ver) + "NIGraphIlp7_v1_time" + to_string(solver_time_limit) + "_alpha" + to_string(alpha)
		+ ".txt";
	ofstream ofsIPcgIlp7;
	ofsIPcgIlp7.open(sIPcgIlp7);
	if (!ofsIPcgIlp7.is_open()) {
		cerr << "Error: PcgIlp7 file "
			<< " not initialized!" << endl;
		throw(-1);
	}
	ostream* osPcgIlp7 = &ofsIPcgIlp7;

	ofstream ofsNIGraphIlp7;
	ofsNIGraphIlp7.open(sNIGraphIlp7);
	if (!ofsNIGraphIlp7.is_open()) {
		cerr << "Error: Not identified graph file file "
			<< " not initialized!" << endl;
		throw(-1);
	}
	ostream* osNIGraphIlp7 = &ofsNIGraphIlp7;
	Graph<unordered_set> G;
	int graph_counter = 0;
	int  IdentifiedPcg_counter = 0;
	int NIgraph_counter = 0;
	while (G.read_nauty_g(isGraphFile) == true) {//graph file
		++graph_counter;
		//DBG1(G);
		DBG1(graph_counter);
		Graph<unordered_set> T;
		int tree_counter = 0;
		//while(T.read_nauty_g(isTreeFile) == true){//tree 
		for (const auto& T : VecTrees) {
			//++tree_counter;
			DBG1(tree_counter);
			DBG1(T);
			//DBG1(alpha);
			IloEnv env;
			IloModel mod(env);
			MSG("About to build model:");

			buildPCG_ILP7<std::unordered_set>(
				mod, G, T, alpha, beta,  varSigma, varLambda, varW, varD1min, varD1max, varD2min, varD2max, varB21, varB22, varB23, varB31, varB32, varB33, var41, varB42, varB43);
			MSG("Model Built");
			shared_ptr <IloCplex> solver;
			try {
				solver = make_shared<IloCplex>(IloCplex(mod));
			}
			catch (const IloException& ex) {
				cout << "CPLEX exception: " << ex << endl;
			}
			catch (const exception& ex) {
				cout << "STD exception: " << ex.what() << endl;
			}
			catch (...) {
				cout << "Don't know what happened..." << endl;
			}
			MSG("Cplex initialized");

			//if (DEBUG) solver->exportModel("ILP7.lp");
			solver->setOut(env.getNullStream());//to suppress all the cplex msgs

			MSG("Before Solving");
			Timer tt; double total_time;
			IloBool solveSuccess;
			solver->setParam(IloCplex::TiLim, solver_time_limit);
			// for n = 9; setting max limit of time for cplex to solve formulation
			tt.reset();//timer
			solveSuccess = solver->solve();

			//  LP file after building the model
			solver->exportModel("ILP7_new.lp");

			total_time = tt.diff();
			if (solver->getStatus() == IloAlgorithm::Optimal)// if in the set limit the problem is solved: note that in this case every ILP is feasible;
				//warning: don't use the above "if" for formulations which can be infeasible 
			{
				MSG("If optimal");
				cout << "     Time: " << total_time << endl;
				MSG("after time");
				cout << "   Status: " << solver->getStatus() << endl;
				MSG("After status");
				try {
					cout << "Objective: " << solver->getObjValue() << endl;
				}
				catch (const IloException& ex) {
					cout << "Objective not extracted" << endl;
				}
				// Solve the model
				solveSuccess = solver->solve();

				// Print After Solving
				cout << "\n Interval Values AFTER Solving:" << endl;
				try {
					cout << "D1min: " << solver->getValue(varD1min) << endl;
					cout << "D1max: " << solver->getValue(varD1max) << endl;
					cout << "D2min: " << solver->getValue(varD2min) << endl;
					cout << "D2max: " << solver->getValue(varD2max) << endl;
				}
				catch (const IloException& ex) {
					cout << "Error extracting interval values" << endl;
				}


				*ostimeFile << "Graph index = " << graph_counter
					<< ",	Tree index = " << (tree_counter + 1)
					<< ",	Objective value = " << (solver->getObjValue())
					<< ",   Time[s]: " << total_time << endl;
				//printing//
				MSG("Before if optimal = 0");
				if (solver->getObjValue() == 0) {//graph is identitfied as PCG due to the current tree
					//so print in the file and brake the tree loop
					cout << "~~~~~~~~~~~~ PCG Identified~~~~~~~~~~~" << endl;
					cout << "Graph " << graph_counter <<
						" is a PCG" << endl;
					cout << "and the tree " << tree_counter + 1 <<
						" is its witness tree" << endl;
					++IdentifiedPcg_counter;
					
					cout << "IdentifiedPcg_counter = " << IdentifiedPcg_counter << endl;
					G.pretty_print(osPcgIlp7, IdentifiedPcg_counter);
					*osPcgIlp7 << endl;
					*osPcgIlp7 << "PCG with witness tree: " << endl;
					*osPcgIlp7 << endl;
					*osPcgIlp7 << "Tree " << tree_counter + 1
						<< ", Order " << G.getN() << endl;
					T.pretty_print_1(osPcgIlp7);
					*osPcgIlp7 << endl;
				


					//Log variables
					*osPcgIlp7 << "Variables: " << endl;
					*osPcgIlp7 << "Objective value = " << solver->getObjValue() << endl;
					typedef IloIterator<IloNumVar> IloVarIterator;
					for (IloVarIterator it(env); it.ok(); ++it) {
						IloNumVar var = *it;
						if (ILOINT == var.getType() && ILOBOOL == var.getType()) {
							int val;
							try {
								val = IloRound(solver->getValue(var));
								*osPcgIlp7 << "  " << var.getName() << ": " << val << endl;
							}
							catch (const IloException& ex) {
								*osPcgIlp7 << "Error extracting " << var.getName() << endl;
								*osPcgIlp7 << ex << endl;
							}
						}
						else { // var.type == ILOFLOAT
							double val;
							try {
							
								val = (solver->getValue(var));
								*osPcgIlp7 << "  " << var.getName() << ": " << val << endl;
							}
				
							catch (const IloException& ex) {
								//cout << " Error Occur 6" << endl; // error 
								*osPcgIlp7 << "Error extracting " << var.getName() << endl;
								*osPcgIlp7 << ex << endl;
							}
						}
					}
					*osPcgIlp7 << "****************************** " << endl;
					break;//break for of Tree
				}//if pcg

				//not identified
				else {//solver->getObjValue() != 0 and this was the last tree then further invest required for this graph
					MSG("in else of optimal!=0");
					if (tree_counter == VecTrees.size() - 1) {// this was the last tree
						++NIgraph_counter;
						cout << "Graph " << graph_counter <<
							" needs further investigaton" << endl;
						cout << "NIgraph_counter = " << NIgraph_counter << endl;

						G.pretty_print(osNIGraphIlp7, NIgraph_counter);
					}//last tree

				}//not identified
				MSG("if optimal");
			}// if solved in set time limit
			else {// not optimially solved			
				cout << "Else not optimal" << endl;
				*ostimeFile << "Graph index = " << graph_counter
					<< "		Not optimal~~~~~~~~~~~~~~~~~~~~~~~~" << "Time: " << total_time <<
					"		Objective value: " << solver->getObjValue() << endl;

				if (tree_counter == VecTrees.size() - 1) {// this was the last tree
					++NIgraph_counter;
					cout << "Graph " << graph_counter <<
						" needs further investigaton" << endl;
					cout << "NIgraph_counter = " << NIgraph_counter << endl;

					G.pretty_print(osNIGraphIlp7, NIgraph_counter);
				}//last tree
				cout << "Else not optimal" << endl;
			}
			solver->end();
			mod.end();//Dm1
			env.end();
			DBG1(tree_counter);
			//DBG1(T);
			MSG("That's all");
			++tree_counter;

		}//for tree
		// DBG1(G);
		DBG1(graph_counter);
	}//while graph

	cout << "NIgraph_counter= " << NIgraph_counter << endl;
	ofstimeFile.close();
	ofsIPcgIlp7.close();
	ofsNIGraphIlp7.close();
	//ifsTreeFile.close();
	ifsGraphFile.close();

}
