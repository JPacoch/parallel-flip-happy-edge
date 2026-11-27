#include "cadical.hpp"
#include <cstddef>
#include <cstdint>

namespace {

struct RhCadical : public CaDiCaL::Terminator {
  CaDiCaL::Solver *solver;
  void *term_state;
  int (*term_fn)(void *);

  RhCadical() : solver(new CaDiCaL::Solver()), term_state(nullptr), term_fn(nullptr) {
    solver->set("quiet", 1);
  }

  ~RhCadical() override {
    if (term_fn) {
      solver->disconnect_terminator();
      term_fn = nullptr;
      term_state = nullptr;
    }
    delete solver;
  }

  bool terminate() override {
    if (!term_fn) {
      return false;
    }
    return term_fn(term_state) != 0;
  }
};

} // namespace

extern "C" {

void *rh_cadical_new() { return static_cast<void *>(new RhCadical()); }

void rh_cadical_free(void *ptr) {
  delete static_cast<RhCadical *>(ptr);
}

void rh_cadical_add(void *ptr, int32_t lit) {
  static_cast<RhCadical *>(ptr)->solver->add(lit);
}

void rh_cadical_add_clause(void *ptr, const int32_t *lits, size_t len) {
  auto *s = static_cast<RhCadical *>(ptr)->solver;
  if (len == 0) {
    s->add(0);
  } else {
    s->clause(lits, len);
  }
}

void rh_cadical_assume(void *ptr, int32_t lit) {
  static_cast<RhCadical *>(ptr)->solver->assume(lit);
}

int32_t rh_cadical_set_option(void *ptr, const char *name, int32_t val) {
  return static_cast<RhCadical *>(ptr)->solver->set(name, val) ? 1 : 0;
}

int32_t rh_cadical_limit(void *ptr, const char *name, int64_t val) {
  return static_cast<RhCadical *>(ptr)->solver->limit(name, val) ? 1 : 0;
}

void rh_cadical_set_terminate(void *ptr, void *state, int (*cb)(void *)) {
  auto *w = static_cast<RhCadical *>(ptr);
  w->term_state = state;
  w->term_fn = cb;
  if (cb) {
    w->solver->connect_terminator(w);
  } else {
    w->solver->disconnect_terminator();
  }
}

int32_t rh_cadical_solve(void *ptr) {
  return static_cast<RhCadical *>(ptr)->solver->solve();
}

int32_t rh_cadical_val(void *ptr, int32_t lit) {
  return static_cast<RhCadical *>(ptr)->solver->val(lit);
}

int32_t rh_cadical_failed(void *ptr, int32_t lit) {
  return static_cast<RhCadical *>(ptr)->solver->failed(lit) ? 1 : 0;
}

int64_t rh_cadical_stat(void *ptr, const char *name) {
  return static_cast<RhCadical *>(ptr)->solver->get_statistic_value(name);
}

const char *rh_cadical_version() { return CaDiCaL::Solver::version(); }

} // extern "C"
