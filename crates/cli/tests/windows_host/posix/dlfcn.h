#pragma once
#define RTLD_NOW 0
#define RTLD_LOCAL 0
__declspec(dllimport) void *LoadLibraryA(const char *file);
__declspec(dllimport) void *GetProcAddress(void *library, const char *name);
__declspec(dllimport) int FreeLibrary(void *library);
static __inline void *dlopen(const char *file, int how) { (void)how; return LoadLibraryA(file); }
static __inline void *dlsym(void *library, const char *name) { return GetProcAddress(library, name); }
static __inline int dlclose(void *library) { return !FreeLibrary(library); }
static __inline const char *dlerror(void) { return "the library or its function is missing"; }
